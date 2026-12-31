import Wetgeving.Rijk.Arbeidsomstandighedenwet.H02.Beleid
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H03.Bijstand
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Behandeling
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ZiekteEnOntslag

/-!
# De Arbeidsomstandighedenwet en het Burgerlijk Wetboek: de zieke werknemer

Art. 4 bouwt voort op de taak van art. 7:658a BW, en art. 14 lid 7 zet een deel van het medisch geheim van art. 7:457 en 7:464 BW opzij.
-/

namespace Wetgeving.Arbeidsomstandighedenwet

open BurgerlijkWetboek (Ziektegeval Behandeling art7_464_lid2_eersteKennis)

/-- **De werkplek aanpassen en iemand weer aan het werk helpen horen bij elkaar.** De gewone werkgever heeft allebei de plichten of geen van beide. -/
theorem art4_naast7_658a (z : Ziektegeval) :
    (Aanpassingsrelatie.werkgever (.arbeidsovereenkomst false)).aanpassen z.ziekVoorEigenWerk = z.taak.contains .eigenBedrijf := by
  obtain ⟨a, b, c, d, e⟩ := z
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- **Een uitzendbureau moet zijn zieke uitzendkracht weer aan het werk helpen, maar hoeft de werkplek niet aan te passen.** Art. 7:658a BW kijkt naar de arbeidsovereenkomst;
voor deze wet is een uitlener geen werkgever. De inlener hoeft het ook niet. -/
theorem uitzendkracht_halvePlicht (z : Ziektegeval) (h : z.ziekVoorEigenWerk = true) : z.taak.contains .eigenBedrijf = true ∧
    (Aanpassingsrelatie.werkgever (.arbeidsovereenkomst true)).aanpassen z.ziekVoorEigenWerk = false ∧
    (Aanpassingsrelatie.werkgever .ingeleend).aanpassen z.ziekVoorEigenWerk = false := by
  refine ⟨by simp [Ziektegeval.taak, h], by simp [Aanpassingsrelatie.aanpassen], rfl⟩

/-- Werk van een bedrijfsarts voor de werkgever: een medische beoordeling of begeleiding in opdracht van een ander (art. 7:446 lid 4 BW). -/
def werkBedrijfsarts : Behandeling := { keuring := some { verband := .arbeidOfWerkzaamheden } }

/-- Art. 14 lid 7: geldt art. 7:457 BW, via art. 7:464 BW, voor de bedrijfsarts bij deze taak? -/
@[artikel "14" 7]
def Arbotaak.geheimBW (t : Arbotaak) : Bool := !t.geheimhoudingBWOpzij && werkBedrijfsarts.geheim false

/-- Art. 14 lid 7: mag de werknemer de uitslag als eerste horen (art. 7:464 lid 2 onder b BW)? -/
@[artikel "14" 7]
def Arbotaak.eersteKennis (t : Arbotaak) (wilUitslag bestaandeVerhouding : Bool) : Bool :=
  !t.geheimhoudingBWOpzij && art7_464_lid2_eersteKennis werkBedrijfsarts wilUitslag bestaandeVerhouding

/-- **Alleen bij de begeleiding van zieken wijkt het geheim van het Burgerlijk Wetboek.** Bij een keuring en op het spreekuur geldt het, al is er geen
behandelingsovereenkomst. -/
theorem art14_lid7_geheim (t : Arbotaak) : (t.geheimBW = true ↔ t ≠ .verzuimbegeleiding) ∧ werkBedrijfsarts.behandelingsovereenkomst = false ∧
    t.geheimBW = (!t.geheimhoudingBWOpzij && Behandeling.geheim { keuring := some { verband := .arbeidOfWerkzaamheden } } false) := by
  refine ⟨?_, by decide, rfl⟩
  have hw : werkBedrijfsarts.geheim false = true := by decide
  have := (spreekuur_geheim t).1
  cases h : t.geheimhoudingBWOpzij <;> simp_all [Arbotaak.geheimBW]

/-- **Een sollicitant kan de uitslag van zijn aanstellingskeuring tegenhouden, een zieke werknemer het advies aan zijn baas niet.** -/
theorem art14_lid7_eersteKennis (l b : Bool) : (Arbotaak.aanstellingskeuring l).eersteKennis true false = true ∧ Arbotaak.verzuimbegeleiding.eersteKennis true b = false := by
  cases l <;> cases b <;> decide

end Wetgeving.Arbeidsomstandighedenwet
