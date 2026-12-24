import Wetgeving.Rijk.Gemeentewet.H01.Begripsbepalingen
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H10.Goedkeuring
import Wetgeving.Rijk.Grondwet.H07.Decentraal

/-!
# Gemeentewet, hoofdstuk XVI: goedkeuring (art. 259 en 266)

Bron: BWBR0005416, toestand 31 januari 2024, geldend op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005416/2024-02-09>
-/

namespace Wetgeving.Gemeentewet

/-- Art. 259 lid 1: waarin staat dat een beslissing goedkeuring nodig heeft. -/
@[artikel "259" 1]
inductive Goedkeuringsgrondslag where
  | wet
  /-- Een provinciale verordening; `krachtensWet`: een wet laat dit aan de provincie over. -/
  | provincialeVerordening (krachtensWet : Bool)
  /-- Een andere regel, zoals een algemene maatregel van bestuur of ministeriële regeling, ook als die op een wet berust. -/
  | andereRegel
  deriving DecidableEq, Repr

/-- Art. 259 lid 1: goedkeuring kan "slechts" bij de wet of krachtens de wet bij provinciale verordening worden geëist. -/
@[artikel "259" 1]
def Goedkeuringsgrondslag.geldig : Goedkeuringsgrondslag → Bool
  | .wet => true
  | .provincialeVerordening k => k
  | .andereRegel => false

vereist Grondwet art "132" lid 3 voor Goedkeuringsgrondslag.geldig omdat "goedkeuring alleen in bij of krachtens de wet te bepalen gevallen"
vereist AlgemeneWetBestuursrecht art "10:26" voor Goedkeuringsgrondslag.geldig omdat "goedkeuring alleen bij of krachtens de wet"

/-- Art. 259 is strenger dan de Awb en de Grondwet: een algemene maatregel van bestuur die op een wet berust, voldoet aan art. 10:26 Awb en
art. 132 lid 3 Grondwet, maar kan een gemeente niet aan goedkeuring onderwerpen. -/
theorem art259_strenger :
    Awb.art10_26_goedkeuringsplichtGeldig true = true ∧ Grondwet.art132_lid3_goedkeuringVereist .krachtensWet = true ∧
      Goedkeuringsgrondslag.andereRegel.geldig = false := by decide

/-- De beslissing die goedkeuring nodig heeft (art. 259 lid 2). -/
@[artikel "259" 2]
inductive GoedTeKeuren where
  | besluit
  /-- Een beslissing die geen besluit in de zin van de Awb is, zoals een privaatrechtelijke. -/
  | andereBeslissing
  deriving DecidableEq, Repr

/-- Art. 259 lid 2: afdeling 10.2.1 van de Awb en art. 266 gelden voor beide: voor besluiten rechtstreeks, voor andere beslissingen van
overeenkomstige toepassing. Zonder goedkeuring werkt dus geen van beide. -/
@[artikel "259" 2]
def GoedTeKeuren.kanWerken (_ : GoedTeKeuren) (vereist_ goedgekeurd : Bool) : Bool := Awb.art10_25_kanInWerkingTreden vereist_ goedgekeurd

vereist AlgemeneWetBestuursrecht art "10:25" voor GoedTeKeuren.kanWerken omdat "geen inwerkingtreding zonder goedkeuring"

/-- Het onthouden van goedkeuring bij koninklijk besluit (art. 266). -/
@[artikel "266" 2, artikel "266" 3]
structure Goedkeuringsonthouding where
  gronden : Awb.Onthouding
  /-- Lid 2: de voordracht is (mede) van Onze Minister, die van BZK. -/
  voordrachtMedeDoorBzk : Bool
  /-- Lid 3: de Raad van State is gehoord. -/
  raadVanStateGehoord : Bool
  /-- Lid 3: aan het gemeentebestuur is overleg geboden (art. 10:30 lid 1 Awb), op deze dag. -/
  overleg : Option Dag
  /-- De dag waarop het ontwerp naar de Raad van State ging. -/
  naarRaadVanState : Dag
  motiveringNoemtOverleg : Bool
  deriving DecidableEq, Repr

/-- Art. 266 lid 2 en 3: de onthouding is in orde. Het overleg komt vóór de Raad van State. -/
@[artikel "266" 2, artikel "266" 3]
def Goedkeuringsonthouding.inOrde (o : Goedkeuringsonthouding) : Bool :=
  o.gronden.toegestaan && o.voordrachtMedeDoorBzk && o.raadVanStateGehoord && o.overleg.any (· < o.naarRaadVanState) &&
    Awb.Goedkeuringsbesluit.toegestaan o.overleg.isSome o.motiveringNoemtOverleg .onthouden

vereist AlgemeneWetBestuursrecht art "10:27" voor Goedkeuringsonthouding.inOrde omdat "gronden voor onthouding"
vereist AlgemeneWetBestuursrecht art "10:30" voor Goedkeuringsonthouding.inOrde omdat "lid 1: overleg; lid 2: motivering"
vereist WetOpDeRaadVanState art "27d" voor Goedkeuringsonthouding.inOrde omdat "van overeenkomstige toepassing op het horen van de Raad van State"

/-- Overleg achteraf herstelt niets: als het ontwerp al bij de Raad van State ligt, is het te laat. -/
theorem Goedkeuringsonthouding.overlegTeLaat (o : Goedkeuringsonthouding) (d : Dag) (h : o.overleg = some d) (hl : ¬ d < o.naarRaadVanState) :
    o.inOrde = false := by simp [inOrde, h, hl]

/-- Art. 266 lid 1: een beslissing die goedkeuring bij koninklijk besluit nodig heeft, gaat naar de minister wie het aangaat; de voordracht
tot onthouding moet daarna ook van de minister van BZK komen (lid 2). -/
@[artikel "266" 1]
def art266_lid1_toezendenAan : Minister := .wieHetAangaat

end Wetgeving.Gemeentewet
