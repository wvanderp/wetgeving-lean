import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Verblijf

/-!
# Vreemdelingenwet 2000: tijdelijke bescherming (art. 1 en 45 lid 6 en 7)

Bron: BWBR0011823, toestand 2026-12-17.
-/

namespace Wetgeving.Vreemdelingenwet2000

/-- De feiten over iemand die zich op tijdelijke bescherming beroept. -/
structure Beschermingsfeiten where
  verblijf : Verblijf
  /-- Art. 1: zijn uitzetting blijft in verband met een asielaanvraag (art. 28) achterwege op grond van Richtlijn 2001/55/EG. -/
  uitzettingAchterwege : Bool
  /-- Zijn asielaanvraag is afgewezen of zijn vergunning ingetrokken (art. 45 lid 1 en 2). -/
  afgewezen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 45 lid 7: het verblijf van wie is afgewezen maar op grond van de richtlijn niet wordt uitgezet, "wordt gelijkgesteld met rechtmatig
verblijf in de zin van artikel 8, onder f". -/
@[artikel "45" 7]
def art45_lid7_gelijkgesteld (b : Beschermingsfeiten) : Bool := b.afgewezen && b.uitzettingAchterwege

/-- Art. 1, "tijdelijke bescherming": rechtmatig verblijf in de zin van art. 8 onder f of h van de vreemdeling wiens uitzetting op grond van de
richtlijn achterwege blijft. -/
@[artikel "1"]
def art1_tijdelijkeBescherming (b : Beschermingsfeiten) (d : Dag) : Bool :=
  art1_vreemdeling b.verblijf.status && b.uitzettingAchterwege &&
    (art45_lid7_gelijkgesteld b || (art8_gronden b.verblijf d).any fun r => r == .f || r == .h)

/-- Art. 45 lid 6: de gevolgen van de afwijzing (vertrekplicht, einde van de verstrekkingen, ontruiming) treden niet in of worden opgeschort zolang
de uitzetting op grond van de richtlijn achterwege blijft. -/
@[artikel "45" 6]
def art45_lid6_gevolgenTredenIn (b : Beschermingsfeiten) : Bool := b.afgewezen && !b.uitzettingAchterwege

/-- **Een Nederlander geniet geen tijdelijke bescherming**, ook niet als hij daarnaast een andere nationaliteit heeft. -/
theorem nederlander_geenTijdelijkeBescherming (b : Beschermingsfeiten) (d : Dag) (h : b.verblijf.status = .nederlander) :
    art1_tijdelijkeBescherming b d = false := by simp [art1_tijdelijkeBescherming, art1_vreemdeling, h]

/-- **Afwijzing van de asielaanvraag beëindigt de tijdelijke bescherming niet**, en zolang zij duurt, treedt geen gevolg van de afwijzing in. -/
theorem afwijzing_beeindigtNiet (b : Beschermingsfeiten) (d : Dag) (hv : art1_vreemdeling b.verblijf.status = true)
    (ha : b.uitzettingAchterwege = true) (hw : b.afgewezen = true) :
    art1_tijdelijkeBescherming b d = true ∧ art45_lid6_gevolgenTredenIn b = false := by
  simp [art1_tijdelijkeBescherming, art45_lid7_gelijkgesteld, art45_lid6_gevolgenTredenIn, hv, ha, hw]

/-- **Een vergunning is geen tijdelijke bescherming.** Wie hier alleen met een vergunning verblijft en geen procedure heeft, valt niet onder de
definitie: art. 1 noemt alleen grond f en h. -/
theorem vergunning_geenTijdelijkeBescherming (d : Dag) (soort : Vergunningsoort) (vanaf : Dag) :
    art1_tijdelijkeBescherming
      { verblijf := { status := .andere, vergunningen := [⟨soort, vanaf, none⟩] }, uitzettingAchterwege := true } d = false := by
  have hg : soort.grond ≠ .f ∧ soort.grond ≠ .h := by
    cases soort <;> simp [Vergunningsoort.grond]
    split <;> simp
  rw [art1_tijdelijkeBescherming, art8_gronden_zonderVerbod _ _ rfl rfl]
  by_cases h : (Vergunning.bestaanbaar ⟨soort, vanaf, none⟩ && Vergunning.geldtOp ⟨soort, vanaf, none⟩ d) = true
  · simp [Verblijf.gronden, Verblijf.alsGemeenschapsonderdaan, art45_lid7_gelijkgesteld, List.filter, h, hg.1, hg.2]
  · simp [Verblijf.gronden, Verblijf.alsGemeenschapsonderdaan, art45_lid7_gelijkgesteld, List.filter, h]

/-- Zonder de richtlijn is er wel rechtmatig verblijf als asielzoeker, maar geen tijdelijke bescherming. -/
theorem asielzoeker_zonderRichtlijn (v : Verblijf) (w : Bool) (d : Dag) : art1_tijdelijkeBescherming ⟨v, false, w⟩ d = false := by
  simp [art1_tijdelijkeBescherming]

end Wetgeving.Vreemdelingenwet2000
