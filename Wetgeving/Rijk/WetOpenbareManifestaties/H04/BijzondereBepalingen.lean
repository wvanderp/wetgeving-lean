import Basis.Verwijzing
import Wetgeving.Rijk.WetOpenbareManifestaties.H02.Bevoegdheden

/-! Wom paragraaf IV, bijzondere bepalingen. -/

namespace Wetgeving.WetOpenbareManifestaties

/-- Wom art. 9 leden 1 en 4: bij wie een gebouw in gebruik is. -/
@[artikel "9"]
inductive Art9_Gebruiker where
  /-- Lid 1: het Internationaal Gerechtshof, een diplomatieke of een consulaire vertegenwoordiging. -/
  | gerechtshofOfVertegenwoordiging
  /-- Lid 4: een volkenrechtelijke organisatie; `verplichting`: Nederland heeft een overeenkomstige verplichting tot
  bescherming op zich genomen. -/
  | volkenrechtelijkeOrganisatie (verplichting : Bool)
  | anders
  deriving DecidableEq, Repr

/-- Wom art. 9 leden 1 en 4: de gebouwen waarvoor de bijzondere bescherming geldt. -/
@[artikel "9"]
def art9_beschermdGebouw : Art9_Gebruiker → Bool
  | .gerechtshofOfVertegenwoordiging => true
  | .volkenrechtelijkeOrganisatie verplichting => verplichting
  | .anders => false

/-- Wom art. 9 lid 1: gedragingen van houders of deelnemers die het functioneren van
een beschermde instelling aantasten, zijn in de nabijheid van haar gebouw verboden. -/
@[artikel "9" 1]
def art9_lid1_verboden (g : Art9_Gebruiker) (nabijGebouw houdtOfNeemtDeel tastFunctionerenAan : Bool) : Bool :=
  art9_beschermdGebouw g && nabijGebouw && houdtOfNeemtDeel && tastFunctionerenAan

/-- Wom art. 9 lid 2: de burgemeester kan tijdens de manifestatie een aanwijzing geven
ter bestrijding van een gedraging als bedoeld in lid 1 (`gedragLid1`, zie `art9_lid1_verboden`). -/
@[artikel "9" 2]
def art9_lid2_grondVoorAanwijzing (tijdensManifestatie gedragLid1 : Bool) : Bool :=
  tijdensManifestatie && gedragLid1

/-- Wom art. 9 lid 3: de burgemeester kan beëindiging en uiteengaan opdragen indien
een aanwijzing uit lid 2 wordt geschonden en de omstandigheden dit vorderen. -/
@[artikel "9" 3]
def art9_lid3_grondVoorBeëindiging (aanwijzingLid2 inStrijdErmee omstandighedenVorderen : Bool) : Bool :=
  aanwijzingLid2 && inStrijdErmee && omstandighedenVorderen

/-- Wom art. 9 lid 5: de betrokken ministers maken de gebouwen uit lid 4 bekend in de
Nederlandse Staatscourant. -/
@[artikel "9" 5]
def art9_lid5_nageleefd (g : Art9_Gebruiker) (bekendgemaaktDoorMinistersInStaatscourant : Bool) : Bool :=
  match g with
  | .volkenrechtelijkeOrganisatie true => bekendgemaaktDoorMinistersInStaatscourant
  | _ => true

/-- Wom art. 9 lid 5 geldt niet voor elk beschermd gebouw: een ambassade hoeft niet in de Staatscourant, het gebouw van een
beschermde organisatie wel. -/
theorem art9_lid5_alleenOrganisaties (g : Art9_Gebruiker) (h : art9_beschermdGebouw g = true) :
    art9_lid5_nageleefd g false = true ↔ g = .gerechtshofOfVertegenwoordiging := by
  cases g with
  | volkenrechtelijkeOrganisatie v => cases v <;> simp_all [art9_beschermdGebouw, art9_lid5_nageleefd]
  | _ => simp_all [art9_beschermdGebouw, art9_lid5_nageleefd]

/-- Wom art. 9 leden 1 tot en met 3 bouwen op elkaar: beëindigen kan alleen na een geschonden aanwijzing, en die alleen bij verboden
gedrag tijdens de manifestatie, bij een beschermd gebouw. -/
theorem art9_lid3_vereistVerbodenGedrag (g : Art9_Gebruiker) (nabij deel tast tijdens strijd omst : Bool)
    (h : art9_lid3_grondVoorBeëindiging
      (art9_lid2_grondVoorAanwijzing tijdens (art9_lid1_verboden g nabij deel tast)) strijd omst = true) :
    g ≠ .anders ∧ g ≠ .volkenrechtelijkeOrganisatie false ∧ nabij = true ∧ tast = true ∧ tijdens = true ∧
      strijd = true ∧ omst = true := by
  simp only [art9_lid3_grondVoorBeëindiging, art9_lid2_grondVoorAanwijzing, art9_lid1_verboden, Bool.and_eq_true] at h
  obtain ⟨⟨⟨ht, ⟨⟨hg, hn⟩, _⟩, hf⟩, hs⟩, ho⟩ := h
  refine ⟨?_, ?_, hn, hf, ht, hs, ho⟩ <;> rintro rfl <;> simp [art9_beschermdGebouw] at hg

/-- Wom art. 9 lid 2 naast art. 6: bij een ambassade kan de burgemeester een aanwijzing geven ook als geen belang van art. 2 speelt.
Op een gewone plek kan dat niet. -/
theorem art9_lid2_ruimerDanArt6 :
    art6_grondVoorAanwijzing true true {} = false ∧
      art9_lid2_grondVoorAanwijzing true
        (art9_lid1_verboden .gerechtshofOfVertegenwoordiging true true true) = true ∧
      art9_lid2_grondVoorAanwijzing true (art9_lid1_verboden .anders true true true) = false := by decide

/-- Wom art. 10: klokgelui bij godsdienstige, levensbeschouwelijke of lijkplechtigheden,
en oproepen tot belijden, zijn toegestaan binnen toepasselijke regels over duur en geluidsniveau. -/
@[artikel "10"]
def art10_toegestaan (klokgeluiBijPlechtigheid oproepTotBelijden
    voldoetRegelsDuurEnGeluidsniveau : Bool) : Bool :=
  (klokgeluiBijPlechtigheid || oproepTotBelijden) && voldoetRegelsDuurEnGeluidsniveau

end Wetgeving.WetOpenbareManifestaties
