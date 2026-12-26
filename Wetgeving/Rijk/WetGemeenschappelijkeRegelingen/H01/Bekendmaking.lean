import Basis.Looptijd
import Wetgeving.Rijk.Bekendmakingswet.H01.Bekendmaking
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Toezicht
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Treffen

/-!
# Wet gemeenschappelijke regelingen, art. 26: bekendmaking en inwerkingtreding van een regeling, en het overgangsrecht van 2022

Bron: BWBR0003740, toestand van 12 februari 2025.
<https://wetten.overheid.nl/BWBR0003740/2025-02-12>
-/

namespace Wetgeving.WetGemeenschappelijkeRegelingen

open Bekendmakingswet (Blad Plaatsing Lichaam)

/-- Van welk soort overheid het blad is waarin de regeling komt. Hoofdstuk V vervangt "gemeentebestuur" niet, ook niet als het lichaam bij een waterschap is gevestigd. In Caribisch Nederland wordt het
gemeentebestuur het eilandbestuur, maar "gemeenteblad" vervangt art. 126 niet; hier geldt dan toch het eigen afkondigingsblad. -/
@[artikel "26" 1, artikel "41" 1, artikel "50a" 1, artikel "52" 1, artikel "62", artikel "74" 1, artikel "84" 1, artikel "126"]
def Hoofdstuk.uitgever (h : Hoofdstuk) : Lichaam :=
  if h == .caribisch then .openbaarLichaamCaribisch else if h.metProvincie then .provincie else if h == .waterschappen then .waterschap else .gemeente

/-- Art. 26 lid 1: het blad: dat van de aangewezen deelnemer of die van de plaats van vestiging. -/
@[artikel "26" 1, artikel "41" 1, artikel "50a" 1, artikel "52" 1, artikel "62", artikel "74" 1, artikel "84" 1]
def Hoofdstuk.blad (h : Hoofdstuk) : Option Blad := Bekendmakingswet.art2_blad h.uitgever

/-- Per hoofdstuk, van I tot en met VII en XIa. **De regeling staat nooit in het blad van het samenwerkingsverband zelf**: dat bestaat nog niet als zij wordt bekendgemaakt. -/
theorem blad_tabel : (Hoofdstuk.europees ++ [Hoofdstuk.caribisch]).map (·.blad) = [some .gemeenteblad, some .provinciaalBlad, some .waterschapsblad, some .provinciaalBlad, some .gemeenteblad, some .provinciaalBlad,
    some .provinciaalBlad, some .afkondigingsblad] ∧ ∀ h : Hoofdstuk, h.blad ≠ Bekendmakingswet.art2_blad .gemeenschappelijkeRegeling := by
  refine ⟨by decide, fun h => by cases h <;> decide⟩

/-- Art. 26 lid 1: wie de regeling bekendmaakt: de deelnemer die de regeling aanwijst, en anders die van de plaats van vestiging. Hij doet dat voor alle deelnemers. -/
@[artikel "26" 1]
def bekendmaker {D : Type} (aangewezen : Option D) (vestiging : D) : D := aangewezen.getD vestiging

/-- Art. 26 lid 3 en 4: vanaf welke dag de regeling, of een wijziging, verlenging, opheffing, toetreding of uittreding, geldt. `none`: zij is niet in het juiste blad bekendgemaakt, of er is geen dag
aangewezen. -/
@[artikel "26" 3, artikel "26" 4]
def inwerkingtreding (h : Hoofdstuk) (p : Option Plaatsing) (aangewezenDag : Option Dag) : Option Dag :=
  match p, aangewezenDag with
  | some p, some d => if h.blad == some p.blad then some (max d p.datum) else none
  | _, _ => none

/-- **Een regeling werkt nooit terug, en zonder bekendmaking in het juiste blad werkt zij niet.** Een eerdere dag in de regeling schuift op naar de bekendmaking, net als bij een verordening. -/
theorem inwerkingtreding_nooitEerder (p d e : Dag) (h : inwerkingtreding .gemeenten (some ⟨.gemeenteblad, p⟩) (some d) = some e) : p ≤ e ∧ d ≤ e ∧ e = Bekendmakingswet.art10_lid2_inwerkingtreding p (some d) := by
  have he : max d p = e := by simpa [inwerkingtreding, Hoofdstuk.blad, Hoofdstuk.uitgever, Hoofdstuk.metProvincie, Hoofdstuk.overheden, Bekendmakingswet.art2_blad] using h
  subst he
  exact ⟨Nat.le_max_right _ _, Nat.le_max_left _ _, rfl⟩

/-- Een verkeerd blad, geen blad of geen dag: dan geldt er niets. -/
theorem inwerkingtreding_eisen (p : Dag) (d : Dag) : inwerkingtreding .gemeenten (some ⟨.staatscourant, p⟩) (some d) = none ∧ inwerkingtreding .provincies (some ⟨.gemeenteblad, p⟩) (some d) = none ∧
    inwerkingtreding .gemeenten none (some d) = none ∧ inwerkingtreding .gemeenten (some ⟨.gemeenteblad, p⟩) none = none ∧ bekendmaker (none : Option Nat) 1 = 1 ∧ bekendmaker (some 2) 1 = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 26 lid 4: voor welke handelingen de bekendmaking geldt: alle, ook opheffing en verlenging, die voor de toestemming van de raad niet meetellen (art. 1 lid 5). -/
@[artikel "26" 4]
def Handeling.bekendmaken : Handeling → Bool
  | .treffen | .wijzigen | .toetreden | .uittreden | .opheffen | .verlengen => true

/-- **Een opheffing moet in het gemeenteblad, maar hoeft niet langs de raad.** -/
theorem bekendmaken_ruimer (w : Handeling) : w.bekendmaken = true ∧ (w.alsTreffen = false ↔ w = .opheffen ∨ w = .verlengen) := by cases w <;> decide

/-- Art. 26 lid 2: wie de gegevens in het landelijke register zet (art. 136): het samenwerkingsverband zelf, bij een centrumgemeente die gemeente, en anders wie de regeling bekendmaakte. -/
@[artikel "26" 2]
inductive Registrant where
  | samenwerkingsverband | centrum | bekendmaker
  deriving DecidableEq, Repr

@[inherit_doc Registrant, artikel "26" 2]
def Vorm.registrant (v : Vorm) : Registrant := if v.eigenBestuur then .samenwerkingsverband else if v == .centrum then .centrum else .bekendmaker

/-- Voor elke vorm is er iemand die het register bijhoudt. -/
theorem registrant_tabel : [Vorm.openbaarLichaam, .gemeenschappelijkOrgaan, .bedrijfsvoeringsorganisatie, .centrum, .geen].map (·.registrant) =
    [.samenwerkingsverband, .samenwerkingsverband, .samenwerkingsverband, .centrum, .bekendmaker] := by decide

/-! ## Overgangsrecht van 1 juli 2022

Artikel V van de wijzigingswet (Stb. 2022, 18) gaf de deelnemers twee jaar om hun regeling aan te passen aan de eisen van 2022, zoals de zienswijzen, de participatie, de evaluatie en de gevolgen van uittreding.
Die tijd is voorbij. Ook het overgangsrecht van de wijziging van 2015 (Stb. 2014, 306, art. VIII–XI) liep na een jaar af. -/

/-- De laatste dag waarop een regeling van vóór 1 juli 2022 nog niet aangepast hoefde te zijn. -/
@[artikel "10" 5, artikel "10" 7, artikel "11a", artikel "9" 1]
def aanpassenVoor : Datum := (⟨2022, 7, 1⟩ : Datum).plusJaren 2

/-- Moet een regeling op deze dag voldoen aan de eisen van 2022? Een regeling van na 1 juli 2022 meteen. -/
@[artikel "10" 5, artikel "10" 7, artikel "11a", artikel "9" 1]
def eisen2022Gelden (getroffen op : Datum) : Bool := decide ((⟨2022, 7, 1⟩ : Datum).nr ≤ getroffen.nr) || decide (aanpassenVoor.nr ≤ op.nr)

/-- **Sinds 1 juli 2024 moet elke gemeenschappelijke regeling aan de nieuwe eisen voldoen**, hoe oud zij ook is. Het overgangsrecht is dus uitgewerkt. -/
theorem overgang_voorbij (g : Datum) : eisen2022Gelden g peildatum = true ∧ eisen2022Gelden ⟨2018, 1, 1⟩ ⟨2024, 6, 30⟩ = false ∧ eisen2022Gelden ⟨2018, 1, 1⟩ ⟨2024, 7, 1⟩ = true ∧
    eisen2022Gelden ⟨2022, 7, 1⟩ ⟨2022, 7, 1⟩ = true := by
  have h : decide (aanpassenVoor.nr ≤ peildatum.nr) = true := by decide +kernel
  exact ⟨by simp [eisen2022Gelden, h], by decide +kernel, by decide +kernel, by decide +kernel⟩

end Wetgeving.WetGemeenschappelijkeRegelingen
