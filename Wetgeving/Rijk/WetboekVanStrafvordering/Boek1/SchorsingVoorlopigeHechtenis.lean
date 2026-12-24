import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Voorarrest

/-!
# Wetboek van Strafvordering, Boek 1, titel IV, tweede afdeling, § 4: schorsing van de voorlopige hechtenis (art. 80–88)

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Waarin de zekerheid bestaat (art. 80 lid 3): gestort geld, van de verdachte of een ander, of de verbintenis van een waarborg. -/
@[artikel "80" 3]
inductive Zekerheid where
  | storting
  | waarborg (schriftelijkBereid : Bool)
  deriving DecidableEq, Repr

def Zekerheid.inOrde : Zekerheid → Bool
  | .storting => true
  | .waarborg bereid => bereid

/-- De voorwaarden bij een schorsing (art. 80 lid 2). -/
@[artikel "80" 2]
structure Schorsingsvoorwaarden where
  /-- 1°: zich niet onttrekken als de schorsing wordt opgeheven. -/
  nietOnttrekkenHechtenis : Bool := true
  /-- 2°: zich niet onttrekken aan de vrijheidsstraf voor het feit. -/
  nietOnttrekkenStraf : Bool := true
  /-- Zijn er voorwaarden over het gedrag? -/
  gedrag : Bool := false
  /-- 3°: medewerking aan vingerafdrukken of een identiteitsbewijs. -/
  identiteit : Bool := false
  deriving DecidableEq, Repr

/-- Art. 80 lid 2: staan de verplichte voorwaarden erin? De derde alleen bij gedragsvoorwaarden. -/
@[artikel "80" 2]
def Schorsingsvoorwaarden.compleet (v : Schorsingsvoorwaarden) : Bool :=
  v.nietOnttrekkenHechtenis && v.nietOnttrekkenStraf && (!v.gedrag || v.identiteit)

/-- Een schorsing van de voorlopige hechtenis. -/
structure Schorsing where
  /-- Lid 1: de verdachte is bereid de voorwaarden na te komen. -/
  bereid : Bool
  voorwaarden : Schorsingsvoorwaarden := {}
  /-- Lid 1 en 5: zekerheid, met het door de rechter bepaalde bedrag in centen. -/
  zekerheid : Option (Zekerheid × Nat) := none
  /-- Lid 7: verlof op grond van de Penitentiaire beginselenwet is mogelijk. -/
  verlofMogelijk : Bool := false
  deriving DecidableEq, Repr

/-- Art. 80 lid 1–3, 5 en 7 en art. 88: kan de rechter schorsen (of opschorten)? Ambtshalve, op vordering of op verzoek. -/
@[artikel "80" 1, artikel "80" 2, artikel "80" 3, artikel "80" 5, artikel "80" 7, artikel "88"]
def Schorsing.mogelijk (s : Schorsing) : Bool :=
  !s.verlofMogelijk && s.bereid && s.voorwaarden.compleet && s.zekerheid.all (·.1.inOrde)

/-- **Zonder de medewerking van de verdachte is er geen schorsing**, ook niet ambtshalve. -/
theorem art80_bereidheidNodig (s : Schorsing) (h : s.bereid = false) : s.mogelijk = false := by simp [Schorsing.mogelijk, h]

/-- Art. 80 lid 4: moeten verdachte en waarborg op het verzoek worden gehoord? Niet als het niet is gemotiveerd of de verdachte al
eens op een schorsingsverzoek is gehoord. -/
@[artikel "80" 4]
def art80_horen (gemotiveerd eerderGehoord : Bool) : Bool := gemotiveerd && !eerderGehoord

/-- Art. 80 lid 6: bij begeleiding wordt de identiteit vastgesteld zoals bij de staande gehouden verdachte (art. 27a lid 1, eerste zin,
en lid 2). -/
@[artikel "80" 6]
def art80_identiteit (gedragsvoorwaarden begeleiding : Bool) : Bool := gedragsvoorwaarden && begeleiding

/-- Art. 81: de rechter kan de schorsing wijzigen; een nieuwe waarborg legt een schriftelijke bereidverklaring over. -/
@[artikel "81" 1, artikel "81" 2]
def art81_wijziging (nieuweWaarborg : Option Zekerheid) : Bool := nieuweWaarborg.all (·.inOrde)

/-- Art. 82: de rechter kan de schorsing altijd opheffen, ambtshalve of op vordering. Hij hoort de verdachte zo mogelijk eerst; niet
horen terwijl het kon is een gebrek. -/
@[artikel "82" 1, artikel "82" 2]
def art82_opheffen (gehoord horenMogelijk : Bool) : Bool := gehoord || !horenMogelijk

/-- Wat de verdachte na de schorsing doet (art. 83). -/
@[artikel "83" 1, artikel "83" 4]
inductive Schending where
  /-- Lid 1: hij komt voorwaarden niet na, en de schorsing wordt daarom opgeheven. -/
  | voorwaarden
  /-- Lid 4: hij onttrekt zich na de opheffing aan de hechtenis. -/
  | onttrekkingHechtenis
  /-- Lid 4: hij onttrekt zich aan de tenuitvoerlegging van zijn straf. -/
  | onttrekkingStraf
  deriving DecidableEq, Repr

/-- Art. 83 lid 1 en 4: vervalt de zekerheid aan de Staat? `none`: de rechter kan ervoor kiezen. -/
@[artikel "83" 1, artikel "83" 4]
def Schending.zekerheidVervalt : Schending → Option Bool
  | .voorwaarden => none
  | .onttrekkingHechtenis | .onttrekkingStraf => some true

/-- Art. 83 lid 2 en 3: de beslissing werkt als een onherroepelijke uitspraak van de burgerlijke rechter. De lijfsdwang op een waarborg
duurt bij onvermogen hoogstens zes maanden (180 dagen, art. 136). -/
@[artikel "83" 2, artikel "83" 3]
def art83_lijfsdwang (bepaald : Nat) (onvermogen : Bool) : Nat := if onvermogen then min bepaald (art136_maand 6) else bepaald

theorem art83_zesMaanden (n : Nat) : art83_lijfsdwang n true ≤ 180 := by
  simp only [art83_lijfsdwang, ite_true]; exact Nat.min_le_right _ _

/-- Art. 84: aanhouding tijdens de schorsing door het openbaar ministerie, bij niet-naleving of vluchtgevaar. De rechter beslist
binnen twee keer vierentwintig uur na de vordering (`minuten`). -/
@[artikel "84" 1, artikel "84" 2]
def art84_aanhouding (nietNageleefd vluchtgevaar vorderingOnverwijld : Bool) (minuten : Nat) : Bool :=
  (nietNageleefd || vluchtgevaar) && vorderingOnverwijld && decide (minuten ≤ etmaal 2)

/-- Art. 85 en 86 lid 3: gaat de zekerheid terug? Als zij niet meer nodig is, en altijd als de voorlopige hechtenis zelf wordt
opgeheven. -/
@[artikel "85", artikel "86" 3]
def art85_teruggave (nogNodig hechtenisOpgeheven : Bool) : Bool := !nogNodig || hechtenisOpgeheven

/-- Art. 86 lid 1: over schorsing beslist de rechter die op dat ogenblik over de hechtenis zelf gaat. De beslissingen worden onverwijld
betekend (lid 4) en zijn meteen uitvoerbaar (lid 5); bij het verhoor mag een raadsman aanwezig zijn (lid 2). -/
@[artikel "86" 1, artikel "86" 2, artikel "86" 4, artikel "86" 5]
def art86_rechter (zittingBegonnen beroepAangetekend : Bool) : Verhoorder :=
  if beroepAangetekend then .lidHoogsteFeitelijkeAanleg else if zittingBegonnen then .lidRechtbank else .rechterCommissaris

/-- Waarover de verdachte in hoger beroep gaat (art. 87 lid 2). -/
@[artikel "87" 2]
inductive Afwijzing where
  | schorsing | opheffing
  deriving DecidableEq, Repr

/-- Art. 87 lid 1: de laatste dag waarop de officier tegen schorsing of wijziging in beroep kan. -/
@[artikel "87" 1]
def art87_officierTot (beschikking : Dag) : Dag := uitersteDag beschikking 14

/-- Art. 87 lid 2 en 3: kan de verdachte in hoger beroep tegen deze afwijzing door de rechtbank? Eenmaal, binnen drie dagen na de
betekening. `eerder` zijn de afwijzingen waartegen hij al in beroep ging; van welke soort maakt niet uit. -/
@[artikel "87" 2, artikel "87" 3]
def Afwijzing.beroepOpen (_ : Afwijzing) (eerder : List Afwijzing) (betekend ingesteld : Dag) : Bool :=
  eerder.isEmpty && tijdig betekend 3 ingesteld

/-- **Eén hoger beroep voor schorsing en opheffing samen.** Wie tegen de weigering van een schorsing in beroep gaat, verspeelt het beroep
tegen elke latere weigering om de hechtenis op te heffen. -/
theorem art87_eenKeer (a b : Afwijzing) (d e : Dag) : a.beroepOpen [b] d e = false := rfl

end Wetgeving.WetboekVanStrafvordering
