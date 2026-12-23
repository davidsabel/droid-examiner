"""Zu jedem Aufgabentyp der passende Abschnitt im Skript (Kapitel-Datei, Überschrift). Geprüft in tests/test_skript.py.

Gibt es keinen passenden Abschnitt, steht der Typ mit Begründung in OHNE_ABSCHNITT; solche Typen dürfen in keinem Level vorkommen.
"""
KAPITEL = {"logik": "Logik", "mengen": "Mengen", "relationen": "Relationen, Funktionen und Abzählbarkeit von Mengen",
           "beweise": "Beweise und Beweisen", "graphen": "Grundlagen der Graphentheorie", "algebra": "Algebraische Grundstrukturen"}

_TABELLE = {
    ("logik", "Was sind Aussagen?"): "L0_aussage",
    ("logik", "Syntax der Aussagenlogik"): "L0_sprech L1_satz_formel L1_formel_satz",
    ("logik", "Semantik der Aussagenlogik"): "L0_junktor L0_junktor_zeile L1_auswerten L1_belegung L1_implikation L1_tabelle L1_zeilen",
    ("logik", "Schaltungsentwurf"): "L4_gatter L4_schaltung",
    ("logik", "Modelle suchen"): "L1_modelle L4_detektiv L4_detektiv_schritte",
    ("logik", "Tautologien und Kontradiktionen"): "L0_begriff L4_klasse L4_folgerung",
    ("logik", "Rechengesetze"): "L2_gesetze L2_tautologie_gesetz L2_vereinfachen",
    ("logik", "Boolesche Funktionen"): "L3_anzahl",
    ("logik", "Vollständige Mengen an Junktoren"): "L3_vollstaendig L3_ausdruecken",
    ("logik", "All- und Existenzaussagen"): "L0_quantor L5_quantoren",
    ("logik", "Quantorregeln"): "L5_negation L5_verteilen",
    ("mengen", "Was sind Mengen?"): "M1_beschreiben M1_element M1_schreibweise M1_potenzmenge_klein M1_intervall",
    ("mengen", "Operationen auf Mengen"): "M1_sprech M2_operation M2_element M2_anzahl M2_venn_lesen M2_venn_klick M2_disjunkt",
    ("mengen", "Mengen und Logik"): "M3_gesetz M3_logik",
    ("mengen", "Kartesisches Produkt"): "M4_produkt M4_paar",
    ("mengen", "Mächtigkeiten und Zählformeln"): "M4_potenz_produkt M5_potenzmenge M5_binom M5_sieb M5_sieb_vorzeichen M5_sieb_alltag M5_sieb_zahlen M5_sieb_einsetzen M5_sieb_umstellen M4_alltag",
    ("relationen", "Relationen"): "R1_anzahl R4_komp_menge R4_komp_element R4_komp_anzahl R4_komp_selbst R4_komp_zeuge R4_umkehr R4_umkehr_element",
    ("relationen", "Äquivalenzrelationen und weitere Eigenschaften von Relationen"):
        "R1_sprech R1_eigenschaft R1_klassen R5_paar_eigenschaft R5_paar_partner R6_mod R6_gleiche_klasse R6_klasse R6_klassen_anzahl R1_abschluss",
    ("relationen", "Funktionen"): "R2_eigenschaft R2_beispiel R2_zuordnung R2_umkehrfunktion",
    ("relationen", "Abzählbarkeit"): "R3_abzaehlbar R3_hilbert",
    ("beweise", "Was kennzeichnet Sätze und Beweise?"): "B1_sprech B1_gegenbeispiel",
    ("beweise", "Beweisarten"): "B2_beweisart",
    ("beweise", "Direkter Beweis"): "B2_luecke B2_ordnen",
    ("beweise", "Kontraposition"): "B1_kontraposition",
    ("beweise", "Fallunterscheidung"): "B3_reste B3_teiler",
    ("beweise", "Schubfachprinzip"): "B4_schubfach B4_kisten",
    ("beweise", "Vollständige Induktion"): "B5_beweis B5_schritt B5_ordnen",
    ("beweise", "Beispiele"): "B5_formel B5_wert",
    ("beweise", "Vollständige Induktion mit anderem Startwert"): "B5_startwert",
    ("beweise", "Induktive Definitionen"): "B6_rekursion",
    ("beweise", "Fibonacci-Zahlen"): "B6_fib",
    ("graphen", "Graphen und grundlegende Begriffe"): "G1_sprech G1_ungerade G1_grad G1_zeichnung G1_teilerfremd "
                                                      "G4_kantenmenge G4_kante_drin G4_vollstaendig G4_kreis G4_gradfolge G4_komplement",
    ("graphen", "Gleichheit und Isomorphie"): "G5_isomorph",
    ("graphen", "Färbungen"): "G2_farben",
    ("graphen", "Adjazenzmatrix"): "G4_adjazenz",
    ("graphen", "Eulergraphen"): "G2_euler G3_modell",
    ("graphen", "Bipartite Graphen"): "G2_bipartit",
    ("graphen", "Bäume"): "G3_baum",
    ("graphen", "Planare Graphen"): "G3_planar",
    ("algebra", "Gruppen"): "A1_sprech A1_eigenschaft A1_neutral A2_inverses A2_gruppe A2_ist_gruppe A2_welche_gruppe A2_axiom_verletzt "
                            "A2_axiom_formel A2_neutral_inverses A2_zusammengesetzt A2_tafel A6_zn_stern A6_inverses_mult",
    ("algebra", "Der erweiterte Euklidische Algorithmus"): "A4_euklid A4_euklid_ggt A4_ggt",
    ("algebra", "Eine Anwendung aus der Kryptographie: Die RSA-Verschlüsselung"): "A4_potenz",
    ("algebra", "Körper"): "A3_koerper A7_koerper_begriff",
}
ABSCHNITT = {}
for _wo, _typen in _TABELLE.items():
    for _g in _typen.split():
        assert _g not in ABSCHNITT, _g
        ABSCHNITT[_g] = _wo

OHNE_ABSCHNITT = {
    "A2_ordnung": "Ordnung eines Gruppenelements: kein Vorlesungsstoff",
    "A3_gleichung": "lineare Gleichungen in ℤₚ lösen: kein Vorlesungsstoff",
}
