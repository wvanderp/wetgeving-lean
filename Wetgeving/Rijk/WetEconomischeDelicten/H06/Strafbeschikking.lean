import Wetgeving.Rijk.WetEconomischeDelicten.H02.Straffen
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Strafbeschikking
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Strafbeschikkingsprocedure

/-!
# Wet op de economische delicten, titel VI: afdoening buiten geding

Bron: BWBR0002063, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 36.
-/

namespace Wetgeving.WetEconomischeDelicten

open Wetgeving.WetboekVanStrafvordering

/-- Art. 36 lid 1: een strafbeschikking kan ook opdragen te herstellen wat is nagelaten of verricht. De
verdachte betaalt dat, "voor zover niet anders wordt bepaald". -/
@[artikel "36" 1]
structure Art36_Aanwijzing where
  herstel : Bool
  andersBepaald : Bool := false
  deriving DecidableEq, Repr

@[artikel "36" 1]
def Art36_Aanwijzing.opKostenVerdachte (a : Art36_Aanwijzing) : Bool := a.herstel && !a.andersBepaald

/-- Kan een economisch delict met een strafbeschikking worden afgedaan? Art. 257a lid 1 Wetboek van
Strafvordering: een overtreding, of een misdrijf met ten hoogste zes jaar gevangenisstraf. -/
def strafbeschikkingMogelijk (v : Voorschrift) (opzettelijk gewoonte terroristischOogmerk : Bool)
    (gekenmerktAlsMisdrijf : Bool := false) : Bool :=
  match v.feitsoort opzettelijk gekenmerktAlsMisdrijf,
      art6_maximum v opzettelijk gewoonte terroristischOogmerk gekenmerktAlsMisdrijf with
  | some soort, some m => art257a_lid1_mogelijk soort m.maanden
  | _, _ => false

/-- Het zwaarste economische delict van art. 6 lid 1 haalt precies de grens van zes jaar; alleen lid 4 gaat
erboven. -/
theorem strafbeschikking_grens (c : Categorie) (o g k : Bool) :
    art257a_lid1_mogelijk (art2_feitsoort c o k) (art6_lid1 c o g k).maanden = true ∧
    art257a_lid1_mogelijk .misdrijf art6_lid4_maximum.maanden = false := by
  refine ⟨?_, by decide⟩
  rcases c with c | c <;> cases c <;> cases o <;> cases g <;> cases k <;> decide

/-- De betalingsverplichtingen uit geldboete en schadevergoedingsmaatregel, in euro. -/
def betalingsverplichtingen (ss : List Art257a_Sanctie) : Nat :=
  (ss.map fun | .geldboete e | .betalingTenBehoeveVanSlachtoffer e => e | _ => 0).sum

/-- Art. 36 lid 2: een rechtspersoon hoeft alleen met bijstand van een raadsman te worden gehoord als die
verplichtingen samen boven € 10.000 uitkomen. Voor een natuurlijke persoon geldt art. 257c lid 2 Wetboek van
Strafvordering: € 2.000. -/
@[artikel "36" 2]
def art36_lid2_raadsmanVereist (rechtspersoon : Bool) (ss : List Art257a_Sanctie) : Bool :=
  if rechtspersoon then decide (10000 < betalingsverplichtingen ss) else art257c_raadsmanVereist (betalingsverplichtingen ss)

/-- **Een ondernemer zonder bv krijgt eerder een raadsman**: moet die bij een rechtspersoon, dan ook bij een natuurlijke persoon. -/
theorem art36_lid2_natuurlijkEerder (ss : List Art257a_Sanctie) (h : art36_lid2_raadsmanVereist true ss = true) :
    art36_lid2_raadsmanVereist false ss = true := by
  simp only [art36_lid2_raadsmanVereist, art257c_raadsmanVereist, ite_true, Bool.false_eq_true, ite_false, decide_eq_true_eq] at h ⊢
  omega

/-- Boete en schadevergoeding tellen samen: € 6.000 en € 4.001 is te veel, € 10.000 precies niet. -/
example :
    art36_lid2_raadsmanVereist true [.geldboete 6000, .betalingTenBehoeveVanSlachtoffer 4001] = true ∧
    art36_lid2_raadsmanVereist true [.geldboete 10000, .taakstraf 100] = false := by decide

end Wetgeving.WetEconomischeDelicten
