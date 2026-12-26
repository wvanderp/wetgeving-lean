import Wetgeving.Rijk.WetEconomischeDelicten.H02.Straffen
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Beslag

/-!
# Wet op de economische delicten, art. 18a: beslag voor de kosten van vernietiging

Bron: BWBR0002063, toestand van 10 november 2026. Art. 18a geldt sinds 1 januari 2026 (Stb. 2025, 333); die wet heeft geen overgangsrecht.

De rechter kan de veroordeelde laten betalen voor het vernietigen van gevaarlijke voorwerpen, zoals vuurwerk of chemicaliën (art. 8 onder d en
8a). Art. 18a maakt beslag mogelijk om dat bedrag later te kunnen innen.
-/

namespace Wetgeving.WetEconomischeDelicten

open Wetgeving.WetboekVanStrafvordering (Feit Beslaggrond Beslagmachtiging Voorwerp Schijnbezit)

/-- Een economisch delict als feit voor het Wetboek van Strafvordering, met de straf van art. 6 lid 1. -/
def economischFeit (c : Categorie) (opzettelijk gewoonte gekenmerkt : Bool) : Feit :=
  let s := art6_lid1 c opzettelijk gewoonte gekenmerkt
  { soort := art2_feitsoort c opzettelijk gekenmerkt, plaats := .andereWet false, straf := { geldboete := .categorie s.geldboete } }

/-- Art. 18a lid 1: beslag tot bewaring van het recht op verhaal, bij verdenking van een misdrijf met een geldboete van de vierde categorie.
`grond`: waarop de maatregel van art. 8 onder d zou berusten. -/
@[artikel "18a" 1]
def art18a_lid1_beslagMogelijk (f : Feit) (verdenking ernstigGevaar : Bool) (grond : Art8_VernietigingGrond) : Bool :=
  verdenking && f.soort == .misdrijf && f.boeteVan 4 && grond.vervuld ernstigGevaar

/-- Art. 18a lid 2: de bepalingen over beslag op grond van art. 94a Wetboek van Strafvordering gelden ook hier. Zo is een machtiging van de
rechter-commissaris nodig (art. 103). Als grond telt hier verhaal van schade, met dezelfde boetegrens. -/
@[artikel "18a" 2]
def art18a_lid2_machtigingVolstaat (m : Beslagmachtiging) (v : Voorwerp) (heterdaad : Bool) : Bool :=
  m.volstaat .verhaalSchade v heterdaad

/-- Art. 18a lid 2 met art. 94a lid 4 en 5: beslag op voorwerpen van een ander, als schijnbezit. -/
@[artikel "18a" 2]
def art18a_lid2_bijAnder (s : Schijnbezit) : Bool := s.beslag

/-- **Bij elk economisch misdrijf kan dit beslag worden gelegd**, want op elk misdrijf van art. 6 lid 1 staat ten minste de vierde categorie. Bij een
overtreding kan het nooit, ook al kan de rechter de maatregel daar wel opleggen. -/
theorem art18a_alleMisdrijven (c : Categorie) (o g k : Bool) (gr : Art8_VernietigingGrond) :
    art18a_lid1_beslagMogelijk (economischFeit c o g k) true true gr =
      (art2_feitsoort c o k == .misdrijf && gr.vervuld true) := by
  have h : (economischFeit c o g k).boeteVan 4 = true := by
    rcases c with c | c <;> cases c <;> cases o <;> cases g <;> cases k <;> rfl
  have hs : (economischFeit c o g k).soort = art2_feitsoort c o k := rfl
  simp [art18a_lid1_beslagMogelijk, h, hs]

/-- **Waarom art. 18a nodig was.** Bij een misdrijf van art. 1 onder 2° zonder gewoonte staat de vierde categorie. Voor de boete zelf kan dan geen
beslag worden gelegd (art. 94a lid 1 Wetboek van Strafvordering), voor de kosten van vernietiging nu wel. -/
theorem art18a_ruimerDanBoete (gr : Art8_VernietigingGrond) (h : gr.vervuld true = true) :
    let f := economischFeit (.art1 .onder2) true false false
    Beslaggrond.verhaalBoete.mogelijk f false true = false ∧ Beslaggrond.verhaalOntneming.mogelijk f false true = false ∧
      art18a_lid1_beslagMogelijk f true true gr = true := by
  refine ⟨by decide, by decide, ?_⟩
  rw [art18a_alleMisdrijven, h]; rfl

/-- Zonder machtiging van de rechter-commissaris is er geen beslag, ook niet op heterdaad. Mondeling kan alleen op heterdaad. -/
theorem art18a_machtigingNodig (v : Voorwerp) (heterdaad : Bool) :
    art18a_lid2_machtigingVolstaat .geen v heterdaad = false ∧ art18a_lid2_machtigingVolstaat .mondeling v false = false ∧
      art18a_lid2_machtigingVolstaat .schriftelijk v heterdaad = true := by
  cases v <;> cases heterdaad <;> decide

/-- Zonder ernstig gevaar voor de leefomgeving of de volksgezondheid zijn er geen kosten te verhalen (art. 8 onder d), en dus geen beslag. -/
theorem art18a_zonderGevaar (f : Feit) (v : Bool) (gr : Art8_VernietigingGrond) : art18a_lid1_beslagMogelijk f v false gr = false := by
  cases gr <;> simp [art18a_lid1_beslagMogelijk, Art8_VernietigingGrond.vervuld]

/-- Bij een ander kan zo tot tweemaal de doorgeschoven waarde worden beslagen (art. 94a lid 5 Wetboek van Strafvordering). -/
theorem art18a_bijAnder_tweemaal (s : Schijnbezit) (h : art18a_lid2_bijAnder s = true) :
    s.waardeDoorgeschoven + s.waardeAndere ≤ 2 * s.waardeDoorgeschoven :=
  WetboekVanStrafvordering.art94a_lid5_tweemaal s h

end Wetgeving.WetEconomischeDelicten
