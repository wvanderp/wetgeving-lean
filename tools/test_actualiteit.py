"""Toets of tools/actualiteit.py alle artikellabels leest en versies goed vergelijkt.

Gebruik:  lake build && python3 -I tools/test_actualiteit.py

De laatste toets legt de labels die het script in de tekst leest naast de labels die Lean zelf kent.
"""
import pathlib
import subprocess
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import actualiteit as act  # noqa: E402


def wet(*artikelen):
    """Een wettekst uit (nummer, tekst, attributen)."""
    return "<wet>" + "".join(f"<artikel {a}><kop><label>Artikel</label><nr>{n}</nr></kop><al>{t}</al></artikel>"
                             for n, t, a in artikelen) + "</wet>"


def verschil(oud, nieuw):
    return act.verschil(act.artikelen(wet(*oud)), act.artikelen(wet(*nieuw)))


class Labels(unittest.TestCase):
    def test_meer_labels_in_een_attribuut(self):
        self.assertEqual(act.labels('@[artikel "7.1", artikel "7.2" 3]\ndef x := 1'), ["7.1", "7.2"])

    def test_verspreid_over_regels_en_naast_andere_attributen(self):
        self.assertEqual(act.labels('@[simp, artikel "A 1",\n  artikel "Na 14" 2,\n  reducible]\ndef x := 1'), ["A 1", "Na 14"])

    def test_los_attribuut(self):
        self.assertEqual(act.labels('attribute [artikel "5a"] x'), ["5a"])

    def test_tekst_buiten_een_attribuut_telt_niet(self):
        self.assertEqual(act.labels('/-- zie artikel "9" -/\n@[artikel "1"]\ndef x := f [artikel "8"]'), ["1"])

    def test_gelijk_aan_wat_lean_kent(self):
        uit = subprocess.run(["lake", "exe", "wetgeving", "labels"], capture_output=True, text=True, check=True).stdout
        lean = {}
        for regel in uit.splitlines():
            sleutel, _, nr = regel.partition(" ")
            lean.setdefault(sleutel, set()).add(act.Regeling.norm(nr))
        self.assertTrue(lean)
        for f in sorted(pathlib.Path("Wetgeving").rglob("Regeling.lean")):
            r = act.Regeling(f)
            with self.subTest(r.sleutel):
                self.assertEqual(r.regels, lean.get(r.sleutel, set()))


class Verschil(unittest.TestCase):
    GOED, NOGNIET = 'status="goed"', 'status="nogniet"'

    def test_gewijzigd_nieuw_en_vervallen(self):
        v = verschil([("1", "a", self.GOED), ("2", "b", self.GOED)],
                     [("1", "c", self.GOED), ("2", "b", 'status="vervallen"'), ("3", "d", self.GOED)])
        self.assertEqual((v["gewijzigd"], v["nieuw"], v["vervallen"], v["straks"]), (["1"], ["3"], ["2"], []))

    def test_nog_niet_in_werking_staat_apart(self):
        v = verschil([("1", "a", self.GOED)], [("1", "a", self.GOED), ("2", "b", self.NOGNIET),
                                               ("3", "c", self.NOGNIET + ' inwerking="2027-04-01"')])
        self.assertEqual((v["nieuw"], v["straks"]), ([], ["2", "3 (vanaf 2027-04-01)"]))

    def test_in_werking_getreden_zonder_andere_tekst_is_gewijzigd(self):
        self.assertEqual(verschil([("1", "a", self.NOGNIET)], [("1", "a", self.GOED)])["gewijzigd"], ["1"])


if __name__ == "__main__":
    unittest.main()
