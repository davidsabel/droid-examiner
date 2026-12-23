"""Echter 3D-Pokal: kleiner Raytracer (Sphere Tracing über Abstandsfunktionen) in numpy.

Kelch + Fuß als Rotationskörper, zwei Henkel (Tori), dunkler Sockel. Goldmaterial mit Spiegelung einer
Studio-Umgebung, Glanzlichtern und weichem Schatten. Ergebnis: N Bilder einer vollen Drehung als Streifen
→ assets/fig/pokal_3d.png (RGBA). Aufruf: ../losspiele/.venv/bin/python pokal_3d.py
"""
import os

import numpy as np
import pygame

HIER = os.path.dirname(os.path.abspath(__file__))
ZIEL = os.path.join(HIER, "assets", "fig", "pokal_3d.png")
B, H = 260, 340          # Bildgröße je Einzelbild
N = 36                   # Bilder pro Umdrehung
SS = 2                   # Überabtastung (Kantenglättung)

# Profil des Rotationskörpers: (Radius, Höhe), von unten nach oben (Fuß → Schaft → Kelch → Rand)
PROFIL = np.array([(0.0, 0.00), (0.62, 0.00), (0.62, 0.08), (0.50, 0.12), (0.22, 0.20), (0.13, 0.32),
                   (0.11, 0.50), (0.16, 0.58), (0.11, 0.66), (0.20, 0.74), (0.52, 0.92), (0.70, 1.18),
                   (0.76, 1.46), (0.80, 1.62), (0.74, 1.62), (0.70, 1.48), (0.64, 1.22), (0.0, 1.10)])


def glatt(punkte, n=8):
    """Catmull-Rom-Spline durch die Außenkontur (Fuß bis Rand), damit der Kelch rund statt kantig wird."""
    aussen, rest = punkte[1:14], punkte[14:]
    q = [punkte[0]]
    for i in range(len(aussen) - 1):
        p0, p1, p2, p3 = aussen[max(i - 1, 0)], aussen[i], aussen[i + 1], aussen[min(i + 2, len(aussen) - 1)]
        for t in np.linspace(0, 1, n, endpoint=False):
            q.append(0.5 * ((2 * p1) + (-p0 + p2) * t + (2 * p0 - 5 * p1 + 4 * p2 - p3) * t * t
                            + (-p0 + 3 * p1 - 3 * p2 + p3) * t ** 3))
    return np.array(q + [aussen[-1]] + list(rest))


PROFIL = glatt(PROFIL)


def seg_abstand(px, py, a, b):
    """Abstand der Punkte (px, py) zur Strecke a–b (2D)."""
    dx, dy = b[0] - a[0], b[1] - a[1]
    t = np.clip(((px - a[0]) * dx + (py - a[1]) * dy) / (dx * dx + dy * dy + 1e-12), 0, 1)
    return np.hypot(px - a[0] - t * dx, py - a[1] - t * dy)


def innen_polygon(px, py, poly):
    """Punkt-in-Polygon (gerade/ungerade Regel) für das geschlossene Profil (gespiegelt an der Achse)."""
    innen = np.zeros(px.shape, bool)
    n = len(poly)
    for i in range(n):
        (x1, y1), (x2, y2) = poly[i], poly[(i + 1) % n]
        kreuzt = ((y1 > py) != (y2 > py)) & (px < (x2 - x1) * (py - y1) / (y2 - y1 + 1e-12) + x1)
        innen ^= kreuzt
    return innen


R0, R1, Y0, Y1, TN = 0.0, 1.2, -0.4, 2.0, 600            # Tabelle des 2D-Abstands zum Profil (schnell)
_TAB = None


def tabelle():
    global _TAB
    if _TAB is None:
        rr, yy = np.meshgrid(np.linspace(R0, R1, TN), np.linspace(Y0, Y1, int(TN * 2)), indexing="xy")
        d = np.full(rr.shape, 1e9)
        for i in range(len(PROFIL) - 1):
            d = np.minimum(d, seg_abstand(rr, yy, PROFIL[i], PROFIL[i + 1]))
        _TAB = np.where(innen_polygon(rr, yy, PROFIL), -d, d)
    return _TAB


def sdf_koerper(p):
    r = np.hypot(p[..., 0], p[..., 2])
    y = p[..., 1]
    tab = tabelle()
    ny, nx = tab.shape
    fx = np.clip((r - R0) / (R1 - R0) * (nx - 1), 0, nx - 1.001)
    fy = np.clip((y - Y0) / (Y1 - Y0) * (ny - 1), 0, ny - 1.001)
    ix, iy = fx.astype(int), fy.astype(int)
    ax, ay = fx - ix, fy - iy
    d = (tab[iy, ix] * (1 - ax) * (1 - ay) + tab[iy, ix + 1] * ax * (1 - ay)
         + tab[iy + 1, ix] * (1 - ax) * ay + tab[iy + 1, ix + 1] * ax * ay)
    aussen = np.hypot(np.maximum(r - R1, 0), np.maximum(np.maximum(Y0 - y, y - Y1), 0))   # außerhalb der Tabelle
    return d + aussen - 0.012                                 # leicht abgerundet


def sdf_henkel(p):
    """Zwei Henkel: halbe Tori in der x-y-Ebene links und rechts am Kelch."""
    d = np.full(p.shape[:-1], 1e9)
    for sx in (-1, 1):
        q = p - np.array([sx * 0.76, 1.32, 0.0])
        q = q * np.array([sx, 1, 1])
        ring = np.hypot(np.hypot(q[..., 0], (q[..., 1]) * 1.1) - 0.27, q[..., 2]) - 0.05
        ring = np.where(q[..., 0] > -0.02, ring, 1e9 * 0 + np.maximum(ring, -q[..., 0] - 0.02))   # nur die äußere Hälfte
        d = np.minimum(d, ring)
    return d


def sdf_sockel(p):
    """Dunkler, leicht abgerundeter Quader unter dem Fuß."""
    q = np.abs(p - np.array([0.0, -0.17, 0.0])) - np.array([0.72, 0.17, 0.72])
    aussen = np.linalg.norm(np.maximum(q, 0), axis=-1)
    return aussen + np.minimum(np.max(q, axis=-1), 0) - 0.03


def szene(p):
    a, b, c = sdf_koerper(p), sdf_henkel(p), sdf_sockel(p)
    gold = np.minimum(a, b)
    return np.minimum(gold, c), np.where(c < gold, 1, 0)        # Abstand, Material (0 Gold, 1 Sockel)


def normale(p):
    e = 0.002
    n = np.stack([szene(p + np.array(v))[0] - szene(p - np.array(v))[0]
                  for v in ((e, 0, 0), (0, e, 0), (0, 0, e))], -1)
    return n / (np.linalg.norm(n, axis=-1, keepdims=True) + 1e-9)


def umgebung(d):
    """Studio-Umgebung für Spiegelungen: kontrastreich – dunkler Raum, helle Softboxen und Lichtstreifen."""
    y = d[..., 1]
    hell = 0.04 + 0.5 * np.clip(y, 0, 1) ** 2
    box = np.exp(-((d[..., 0] - 0.55) ** 2 + (d[..., 1] - 0.6) ** 2) / 0.03) * 4.0
    box += np.exp(-((d[..., 0] + 0.75) ** 2 + (d[..., 1] - 0.25) ** 2) / 0.02) * 2.5
    streifen = np.exp(-(d[..., 1] - 0.05) ** 2 / 0.004) * 1.6           # heller Horizontstreifen
    streifen += np.exp(-((d[..., 2] - 0.8) ** 2) / 0.01) * 1.2 * (y > -0.3)
    boden = np.clip(-y, 0, 1) * 0.5
    w = hell + box + streifen + boden
    return np.stack([w, w * 0.92, w * 0.80], -1)                 # warmes Studiolicht


def rotiere(p, w):
    c, s = np.cos(w), np.sin(w)
    x, z = p[..., 0] * c - p[..., 2] * s, p[..., 0] * s + p[..., 2] * c
    return np.stack([x, p[..., 1], z], -1)


def bild(winkel):
    bb, hh = B * SS, H * SS
    ys, xs = np.mgrid[0:hh, 0:bb]
    u = (xs - bb / 2) / hh * 2.0
    v = -(ys - hh * 0.5) / hh * 2.0
    auge = np.array([0.0, 0.95, 4.6])
    d = np.stack([u, v - 0.02, np.full(u.shape, -2.5)], -1)
    d /= np.linalg.norm(d, axis=-1, keepdims=True)
    o = np.broadcast_to(auge, d.shape).copy()
    o, d = rotiere(o, winkel).reshape(-1, 3), rotiere(d, winkel).reshape(-1, 3)   # Kamera kreist = Pokal dreht sich
    t = np.zeros(len(o))
    getroffen = np.zeros(len(o), bool)
    aktiv = np.ones(len(o), bool)
    for _ in range(160):
        idx = np.flatnonzero(aktiv)
        if not len(idx):
            break
        p = o[idx] + d[idx] * t[idx, None]
        dist, _ = szene(p)
        t[idx] += dist * 0.9
        treffer = dist < 0.0015
        getroffen[idx[treffer]] = True
        aktiv[idx[treffer | (t[idx] > 9)]] = False
    farbe = np.zeros((len(o), 3))
    alpha = getroffen.astype(float)
    p = o[getroffen] + d[getroffen] * t[getroffen, None]
    n = normale(p)
    _, mat = szene(p)
    dv = d[getroffen]
    refl = dv - 2 * np.sum(dv * n, -1, keepdims=True) * n
    licht = rotiere(np.array([[0.5, 0.8, 0.6]]) / np.linalg.norm([0.5, 0.8, 0.6]), winkel)[0]
    diff = np.clip(np.sum(n * licht, -1), 0, 1)
    spec = np.clip(np.sum(refl * licht, -1), 0, 1) ** 60
    fres = 0.6 + 0.4 * (1 - np.clip(-np.sum(dv * n, -1), 0, 1)) ** 4
    gold = np.array([1.0, 0.62, 0.16])
    env = umgebung(rotiere(refl, -winkel))
    c_gold = gold * (0.05 + 0.18 * diff[:, None]) + env * gold * fres[:, None] * 1.7 + spec[:, None] * 2.5
    holz = np.array([0.16, 0.09, 0.06])
    c_sock = holz * (0.35 + 0.9 * diff[:, None]) + env * 0.06 + spec[:, None] * 0.25
    c = np.where(mat[:, None] == 0, c_gold, c_sock)
    c = c / (1 + c * 0.35)                                   # weiche Tonwertkurve (keine harten Spitzen)
    farbe[getroffen] = c
    rgba = np.concatenate([farbe, alpha[..., None]], -1).reshape(hh, bb, 4)
    rgba = rgba.reshape(H, SS, B, SS, 4).mean(axis=(1, 3))   # Überabtastung zusammenfassen
    rgb = np.clip(rgba[..., :3] / np.maximum(rgba[..., 3:], 1e-6), 0, 1) ** (1 / 2.2)
    return np.concatenate([rgb * 255, rgba[..., 3:] * 255], -1).astype(np.uint8)


def main():
    pygame.init()
    streifen = pygame.Surface((B * N, H), pygame.SRCALPHA)
    for i in range(N):
        a = bild(2 * np.pi * i / N)
        f = pygame.image.frombuffer(np.ascontiguousarray(a).tobytes(), (B, H), "RGBA")
        streifen.blit(f, (i * B, 0))
        print(i + 1, "/", N, flush=True)
    pygame.image.save(streifen, ZIEL)
    print(ZIEL)


if __name__ == "__main__":
    import sys
    if sys.argv[1:] == ["probe"]:
        pygame.init()
        a = bild(0.5)
        pygame.image.save(pygame.image.frombuffer(np.ascontiguousarray(a).tobytes(), (B, H), "RGBA"),
                          os.path.join(os.environ.get("TMPDIR", "/tmp"), "pokal_probe.png"))
    else:
        main()
