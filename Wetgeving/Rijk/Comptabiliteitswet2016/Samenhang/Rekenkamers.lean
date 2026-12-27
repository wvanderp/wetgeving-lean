import Wetgeving.Rijk.Comptabiliteitswet2016.H07.BuitenHetRijk
import Wetgeving.Rijk.Comptabiliteitswet2016.H07.Rekenkamer
import Wetgeving.Rijk.Comptabiliteitswet2016.H03.Normen
import Wetgeving.Rijk.Gemeentewet.H04a.Rekenkamer
import Wetgeving.Rijk.Gemeentewet.H11a.Rekenkameronderzoek

/-!
# De Algemene Rekenkamer naast de gemeentelijke rekenkamer

Hetzelfde bedrijf kan door beide worden onderzocht. De regels lijken op elkaar, maar niet overal.
-/

namespace Wetgeving.Comptabiliteitswet2016

/-- Het aandelenbezit van de Staat gezien vanuit één gemeente: haar eigen aandelen, en die van de Staat en andere decentrale overheden. -/
def vanuitGemeente (geplaatst staat gemeente anderen : Nat) : Gemeentewet.Aandelen := ⟨geplaatst, gemeente, staat + anderen⟩

/-- **Heeft de Staat ook maar één aandeel in een bedrijf dat een gemeente met andere overheden beheerst, dan kunnen beide rekenkamers er terecht.** -/
theorem bedrijf_beideRekenkamers (g s x a : Nat) (hs : 0 < s) (h : (vanuitGemeente g s x a).onderdeel = some 'c') : (Staatsaandelen.mk g s (x + a)).onderF = true ∧ (Staatsaandelen.mk g s (x + a)).reikwijdte = .volledig := by
  have hF : (Staatsaandelen.mk g s (x + a)).onderF = true := by
    unfold Gemeentewet.Aandelen.onderdeel vanuitGemeente at h
    simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    split at h
    · cases h
    · split at h
      · simp at h
      · split at h
        · simp only [Staatsaandelen.onderF, Bool.and_eq_true, decide_eq_true_eq]; omega
        · cases h
  exact ⟨hF, by simp [Staatsaandelen.reikwijdte, hF]⟩

/-- **Met een klein belang ziet de Algemene Rekenkamer wat een gemeentelijke rekenkamer niet ziet.** Bij 5% heeft zij de jaarrekening; een gemeente heeft meer dan de helft nodig, alleen of met anderen. Precies de helft is voor beide niet genoeg voor een volledig onderzoek. -/
theorem kleinBelang_verschil : (Staatsaandelen.mk 100 5 0).reikwijdte = .jaarrekeningViaMinister ∧ (vanuitGemeente 100 0 5 0).onderdeel = none ∧ (Staatsaandelen.mk 100 50 0).reikwijdte ≠ .volledig ∧ (vanuitGemeente 100 0 50 0).onderdeel = none ∧ (Staatsaandelen.mk 100 51 0).reikwijdte = .volledig ∧
    (vanuitGemeente 100 0 51 0).onderdeel = some 'b' := by decide

/-- **De Algemene Rekenkamer controleert het jaarverslag, een gemeentelijke rekenkamer de jaarrekening juist niet**: die is voor de accountant. Doelmatigheid onderzoeken beide. -/
theorem jaarrekening_verschil : (Normobject.informatie true true).onderzochtDoorRekenkamer = true ∧ Gemeentewet.Onderzoeksvraag.controleJaarrekening.voorRekenkamer = false ∧ .doelmatig ∈ Normobject.financieelBeheer.getoetst ∧ Gemeentewet.Onderzoeksvraag.doelmatigheid.voorRekenkamer = true := by decide

/-- De ontslagreden van een gemeentelijk rekenkamerlid in de woorden van deze wet, voor zover zij er een tegenhanger heeft. -/
def vertrekVan : Gemeentewet.Ontslagreden → Vertrekreden
  | .eigenVerzoek => .eigenVerzoek
  | _ => .wrraGrond

/-- **Een gemeenteraad ontslaat zijn eigen controleur, de Tweede Kamer en de regering kunnen dat niet.** Bij een misdrijf moet de raad het zelfs; bij de Algemene Rekenkamer beslist de Hoge Raad. -/
theorem ontslag_onafhankelijker (r : Gemeentewet.Ontslagreden) (h : r ≠ .eigenVerzoek) : (vertrekVan r).doorHogeRaad = some true ∧ Gemeentewet.Ontslagreden.misdrijf.rekenkamer = .moet ∧ (vertrekVan .eigenVerzoek).doorHogeRaad = some false := by
  cases r <;> first | exact absurd rfl h | decide

end Wetgeving.Comptabiliteitswet2016
