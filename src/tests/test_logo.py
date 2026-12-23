import unittest

import pygame

from tests import hilfe
import spiel


class LogoTest(unittest.TestCase):
    def test_teile_ergeben_das_ganze_und_kopf_blinzelt(self):
        hilfe.neue_app()
        lo = spiel.Logo()
        self.assertEqual(len(lo.teile), len("THE") // 3 + len("DROID") + len("EXAMINER"))
        a, b = pygame.Surface((spiel.W, spiel.H)), pygame.Surface((spiel.W, spiel.H))
        lo.zeichnen(a, (640, 330), 820, 1.0)
        lo.zeichnen(b, (640, 330), 820, 1.0, einfall=lo.DAUER - 0.001)        # kurz vor Schluss sitzt jedes Teil fast am Platz
        ra, rb = (pygame.mask.from_threshold(x, (255, 255, 255), (60, 60, 60)).get_bounding_rects()[0] for x in (a, b))
        self.assertLessEqual(abs(ra.x - rb.x) + abs(ra.y - rb.y), 4)
        self.assertEqual(set(lo.koepfe), {"standard", "weihnacht", "ostern"})
        for thema, k in lo.koepfe.items():
            self.assertNotEqual(pygame.image.tobytes(k[0], "RGBA"), pygame.image.tobytes(k[2], "RGBA"), thema)


if __name__ == "__main__":
    unittest.main()
