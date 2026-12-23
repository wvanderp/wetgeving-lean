import Basis.Verwijzing
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Verblijf

/-!
# Vreemdelingenbesluit 2000, art. 3.1 en 3.3

Bron: BWBR0011825, toestand 1 januari 2024 uit de BWB-repository, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0011825/2024-02-09>

Art. 3.1 vult art. 8 onder f en g Vw in (blijft uitzetting achterwege?), art. 3.3 de vrije termijn
van art. 12 Vw. De beperkingen van art. 3.4 lid 1 staan als `Vreemdelingenwet2000.Beperking`.
-/

namespace Wetgeving.Vreemdelingenbesluit2000

/-- Art. 3.1 lid 1: een reguliere aanvraag, of een verlenging of wijziging, schort de uitzetting op,
behalve naar het voorlopig oordeel van de minister in de gevallen a en b. -/
@[artikel "3.1" 1]
def art3_1_lid1_achterwege (herhaaldeAanvraag gevaar : Bool) : Bool := !(herhaaldeAanvraag || gevaar)

/-- Art. 3.1 lid 2: de uitzonderingen a–e bij een eerste of volgende asielaanvraag. -/
@[artikel "3.1" 2]
structure Asieluitzonderingen where
  a_opvolgendNaAfwijzingOpvolgende : Bool := false
  b_eerderNietInBehandeling : Bool := false
  c_overleveringAanLidstaatOfTribunaal : Bool := false
  d_uitleveringAanDerdeLand : Bool := false
  e_louterVertraging : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3.1 lid 2 en 3: een asielaanvraag schort de uitzetting op, tenzij een uitzondering geldt;
de uitzonderingen gelden niet bij strijd met het Vluchtelingenverdrag, Unierecht, het EVRM of het
Antifolterverdrag. -/
@[artikel "3.1" 2]
def art3_1_lid2_3_achterwege (u : Asieluitzonderingen) (verdragsschendingBijUitzetting : Bool) : Bool :=
  verdragsschendingBijUitzetting ||
    !(u.a_opvolgendNaAfwijzingOpvolgende || u.b_eerderNietInBehandeling ||
      u.c_overleveringAanLidstaatOfTribunaal || u.d_uitleveringAanDerdeLand || u.e_louterVertraging)

/-- Art. 3.3 lid 1: de groepen. Waar het besluit de duur aan het visum of de reis overlaat, is die
invoer. -/
@[artikel "3.3" 1]
inductive Groep where
  /-- a: doorreis, met de noodzakelijke reistijd in dagen. -/
  | doorreis (noodzakelijkeDagen : Nat)
  /-- b: reisvisum, met de duur daarvan. -/
  | reisvisum (dagen : Nat)
  /-- c: verblijf van ten hoogste 90 dagen; `verlengd`: door de minister wegens bijzondere
  omstandigheden. -/
  | kortVerblijf (verlengd : Bool)
  /-- d: visum voor langere duur of verblijfstitel van een andere Schengenstaat. -/
  | schengentitel (verlengd : Bool)
  /-- e: machtiging tot voorlopig verblijf, met de geldigheidsduur daarvan; de termijn eindigt eerder
  zodra de vreemdeling verblijf onder art. 8 a Vw verkrijgt. -/
  | mvv (geldigheidsduur : Nat)
  /-- f: EU-langdurig ingezetene uit een andere lidstaat, en gezin. -/
  | langdurigIngezeteneElders
  /-- Lid 4: onderzoeker van een andere lidstaat en gezin (binnen een periode van 360 dagen). -/
  | onderzoekerMobiliteit
  /-- Lid 5: student van een andere lidstaat. -/
  | studentMobiliteit
  /-- g. -/
  | andere
  deriving DecidableEq, Repr

/-- Art. 3.3 lid 1, 4 en 5: de vrije termijn in dagen. -/
@[artikel "3.3"]
def art3_3_dagen : Groep → Nat
  | .doorreis n | .reisvisum n | .mvv n => n
  | .kortVerblijf verlengd | .schengentitel verlengd => if verlengd then 180 else 90
  | .langdurigIngezeteneElders => 90
  | .onderzoekerMobiliteit => 180
  | .studentMobiliteit => 360
  | .andere => 8

/-- Art. 12 lid 2 Vw begrenst elke termijn op 180 dagen; art. 3.3 lid 5 van het besluit geeft
mobiele studenten 360 dagen. Naar de letter gaat het besluit daarmee boven de wet uit. -/
theorem art3_3_lid5_bovenWettelijkMaximum : 180 < art3_3_dagen .studentMobiliteit := by decide

/-- Art. 3.3 lid 2 en 3: bij een reisvisum en bij kort verblijf eindigt de termijn uiterlijk op de
achtste dag nadat blijkt dat de vreemdeling langer wil blijven. `voornemen` telt de dagen sinds
inreis tot die omstandigheden (0 op de dag van inreis). De achtste dag daarna hoort nog bij de
termijn en is, met de dag van inreis als eerste dag, dag `n + 9`. -/
@[artikel "3.3" 2]
def art3_3_lid2_3_dagen (g : Groep) (voornemen : Option Nat) : Nat :=
  match g, voornemen with
  | .reisvisum _, some n | .kortVerblijf _, some n => min (art3_3_dagen g) (n + 9)
  | _, _ => art3_3_dagen g

/-- Blijkt het voornemen op de dag van inreis (dag 100), dan is dag 108 de laatste dag. -/
example :
    let t : Vreemdelingenwet2000.VrijeTermijn :=
      { inreis := 100, dagen := art3_3_lid2_3_dagen (.kortVerblijf false) (some 0) }
    Vreemdelingenwet2000.art12_toegestaan t 108 = true ∧
      Vreemdelingenwet2000.art12_toegestaan t 109 = false := by decide

/-- De vrije termijn voor art. 8 onder i Vw. -/
def vrijeTermijn (inreis : Dag) (g : Groep) (voornemen : Option Nat := none) :
    Vreemdelingenwet2000.VrijeTermijn :=
  { inreis := inreis, dagen := art3_3_lid2_3_dagen g voornemen }

end Wetgeving.Vreemdelingenbesluit2000
