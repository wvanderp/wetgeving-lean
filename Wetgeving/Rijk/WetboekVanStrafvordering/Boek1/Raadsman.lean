import Basis.Verwijzing

/-!
# Wetboek van Strafvordering, art. 28, 37, 38, 43 en 44: de raadsman

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024. Alleen wat art. 5 lid 2 Wet
tijdelijk huisverbod van overeenkomstige toepassing verklaart.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Art. 28 lid 1: het recht op bijstand door een raadsman. -/
@[artikel "28" 1]
def art28_lid1_rechtOpBijstand : Bool := true

/-- Art. 37: wie als raadsman wordt toegelaten. -/
@[artikel "37"]
inductive Art37_Hoedanigheid where
  /-- Lid 1: advocaat op het tableau van de Nederlandse orde van advocaten. -/
  | ingeschrevenAdvocaat
  /-- Lid 2: persoon van art. 16b of 16h Advocatenwet; `samenwerkend`: met een in Nederland ingeschreven
  advocaat overeenkomstig art. 16e of 16j van die wet. -/
  | buitenlandseAdvocaat (samenwerkend : Bool)
  | anders
  deriving DecidableEq, Repr

@[artikel "37"]
def art37_toegelaten : Art37_Hoedanigheid → Bool
  | .ingeschrevenAdvocaat => true
  | .buitenlandseAdvocaat samenwerkend => samenwerkend
  | .anders => false

/-- Art. 38 lid 1–3: wie de raadsman kiest. -/
@[artikel "38"]
inductive Art38_Kiezer where
  | zelf
  | wettigeVertegenwoordiger
  /-- Lid 3: echtgenoot, geregistreerde partner of meest gerede verwant tot en met de vierde graad. -/
  | partnerOfVerwant
  deriving DecidableEq, Repr

/-- Art. 38 lid 1–3: partner of verwant mag alleen kiezen als de betrokkene zijn wil niet kan uiten en
geen wettige vertegenwoordiger heeft. -/
@[artikel "38"]
def art38_magKiezen (verhinderdWilTeUiten heeftVertegenwoordiger : Bool) : Art38_Kiezer → Bool
  | .zelf => true
  | .wettigeVertegenwoordiger => heeftVertegenwoordiger
  | .partnerOfVerwant => verhinderdWilTeUiten && !heeftVertegenwoordiger

/-- Art. 43 lid 2 en 3: wat een aangewezen raadsman aan een ander kan overlaten. -/
@[artikel "43"]
inductive Art43_Overlaten where
  /-- Lid 2: waarneming van bepaalde verrichtingen. -/
  | waarneming
  /-- Lid 3: overdracht van de zaak. -/
  | overdracht
  deriving DecidableEq, Repr

/-- Art. 43 lid 3: alleen een overdracht moet worden gemeld. -/
@[artikel "43" 3]
def art43_meldingVereist : Art43_Overlaten → Bool
  | .waarneming => false
  | .overdracht => true

/-- Art. 44 lid 1 en 3: er komt een andere raadsman als de aangewezen raadsman verhinderd is zonder dat
hij in waarneming heeft voorzien, of op verzoek van hem of de betrokkene. Lid 1: "zo nodig"; lid 3:
"kan". -/
@[artikel "44"]
def art44_anderAanwijzen (verhinderd waarnemingGeregeld nodig verzoek : Bool) : Bool :=
  (verhinderd && !waarnemingGeregeld && nodig) || verzoek

end Wetgeving.WetboekVanStrafvordering
