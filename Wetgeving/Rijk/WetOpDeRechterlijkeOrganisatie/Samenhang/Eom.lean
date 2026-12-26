import Wetgeving.Europa.VerordeningEOM.H03.Aanklagers
import Wetgeving.Europa.VerordeningEOM.H04.Bevoegdheid
import Wetgeving.Europa.VerordeningEOM.H05.Onderzoek
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H04a.Eom

/-!
# De Wet op de rechterlijke organisatie en de Verordening Europees Openbaar Ministerie

Hoofdstuk 4a geeft de Europese aanklagers hun Nederlandse bevoegdheden. Wanneer zij die hebben, bepaalt de verordening.
-/

namespace Wetgeving.WetOpDeRechterlijkeOrganisatie

open VerordeningEOM (Feit Overname Kandidaat art13_lid1_bevoegd art16_lid1_voordracht art17_lid1_voordracht)

/-- **De gedelegeerd Europees aanklager heeft Nederlandse bevoegdheden precies voor de taken van het EOM** (art. 4 van de verordening). Bij
btw-fraude binnen één land heeft hij ze dus niet. -/
theorem art144a_taakEOM (f : Feit) (d : Bevoegdheidsdrager) :
    EuropeesAanklager.gedelegeerd.bevoegd d f.taakEOM = f.taakEOM ∧
    ∀ schade a b, EuropeesAanklager.gedelegeerd.bevoegd d (Feit.mk (.btwFraude 1) schade a b).taakEOM = false := by
  refine ⟨by simp [EuropeesAanklager.bevoegd], fun schade a b => ?_⟩
  simp [EuropeesAanklager.bevoegd, Feit.taakEOM, Feit.bevoegd]

/-- **Art. 144a geeft de bevoegdheden "ten behoeve van" de taken; een vrije hand is dat niet.** Een gedelegeerd Europees aanklager kan in een
zaak alleen iets als het feit bij de taken van het EOM hoort en de zaak van hem is omdat hij haar begon, kreeg of overnam (art. 13 lid 1 van
de verordening). -/
theorem bevoegdInZaak_iff (e : EuropeesAanklager) (he : e = .gedelegeerd) (f : Feit) (d : Bevoegdheidsdrager) (z t g : Bool) :
    e.bevoegd d (f.taakEOM && art13_lid1_bevoegd z t g) = true ↔ f.taakEOM = true ∧ (z = true ∨ t = true ∨ g = true) := by
  subst he
  simp [EuropeesAanklager.bevoegd, art13_lid1_bevoegd, or_assoc]

/-- **De Europese aanklager krijgt die bevoegdheden alleen met toestemming van de permanente kamer** (art. 28 lid 4 van de verordening). -/
theorem art144b_overname (o : Overname) (f : Feit) (d : Bevoegdheidsdrager)
    (h : (EuropeesAanklager.europees o.toegestaan).bevoegd d f.taakEOM = true) : o.goedgekeurd = true ∧ f.taakEOM = true := by
  simp only [EuropeesAanklager.bevoegd, Bool.and_eq_true] at h
  exact ⟨(VerordeningEOM.overname_nietAlleen o h.2).1, h.1⟩

/-- De hele voordracht van een Europese aanklager: art. 144e van de wet en art. 16 lid 1 van de verordening. -/
def voordrachtEuropees (doorMinister collegeGehoord : Bool) (ks : List Kandidaat) : Bool :=
  art144e_voordracht doorMinister collegeGehoord && art16_lid1_voordracht ks

/-- **De minister kan niet met één kandidaat komen.** Art. 144e zwijgt over het aantal, maar de verordening eist er drie. Voor gedelegeerd
aanklagers geldt geen vast aantal per voordracht, wel ten minste twee per land. -/
theorem voordracht_aantal (m c : Bool) (ks : List Kandidaat) (h : voordrachtEuropees m c ks = true) :
    ks.length = 3 ∧ art144e_voordracht m c = true ∧ art17_lid1_voordracht ks = true := by
  simp only [voordrachtEuropees, art16_lid1_voordracht, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨h.2.1, h.1, ?_⟩
  simp only [art17_lid1_voordracht, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨by omega, fun k hk => k.hogerIsStrenger (h.2.2 k hk)⟩

/-- **Een officier in opleiding past in art. 144c, maar niet in de verordening** als hij de nodige ervaring mist (art. 17 lid 2). -/
theorem art144c_opleiding : art144c_benoembaar .officierInOpleiding .functioneel = true ∧
    (Kandidaat.mk true true false false).geschiktAlsGedelegeerd = false := by decide

end Wetgeving.WetOpDeRechterlijkeOrganisatie
