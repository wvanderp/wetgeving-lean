import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H01.Begrippen

/-!
# Awb, art. 1:4 en 1:5: bestuursrechter, bezwaar en beroep

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>
-/

namespace Wetgeving.Awb

/-- Het procesrecht dat een gerecht toepast, voor zover art. 1:4 lid 3 dat onderscheidt. -/
@[artikel "1:4" 3]
inductive Art1_4_Procesrecht where
  /-- Hoofdstuk 8 Awb, ook bij overeenkomstige toepassing. -/
  | hoofdstuk8
  /-- Een hoofdstuk van de Wet administratiefrechtelijke handhaving verkeersvoorschriften. -/
  | wahv (hoofdstuk : Nat)
  | ander
  deriving DecidableEq, Repr

/-- Art. 1:4 lid 3: een gerecht van de rechterlijke macht is bestuursrechter voor zover hoofdstuk 8 of de Wahv, met
uitzondering van hoofdstuk VIII (de inning), van toepassing is. -/
@[artikel "1:4" 3]
def art1_4_lid3_bestuursrechter : Art1_4_Procesrecht → Bool
  | .hoofdstuk8 => true
  | .wahv h => h != 8
  | .ander => false

/-- Een orgaan dat misschien bestuursrechter is. -/
@[artikel "1:4"]
inductive Art1_4_Orgaan where
  /-- Een tot de rechterlijke macht behorend gerecht (art. 2 Wet op de rechterlijke organisatie). -/
  | rechterlijkeMacht (gerecht : WetOpDeRechterlijkeOrganisatie.Gerecht) (past : Art1_4_Procesrecht)
  /-- Een ander orgaan, zoals de Afdeling bestuursrechtspraak van de Raad van State. -/
  | ander (onafhankelijk bijWetIngesteld metBestuursrechtspraakBelast : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:4 lid 1 en 3. Lid 3 is gelezen als de volledige maatstaf voor gerechten van de rechterlijke macht. -/
@[artikel "1:4" 1, artikel "1:4" 3]
def art1_4_bestuursrechter : Art1_4_Orgaan → Bool
  | .rechterlijkeMacht _ p => art1_4_lid3_bestuursrechter p
  | .ander onafhankelijk bijWet belast => onafhankelijk && bijWet && belast

/-- Art. 1:4 lid 2: een bestuursrechter die in hoger beroep oordeelt. -/
@[artikel "1:4" 2]
def art1_4_lid2_hogerberoepsrechter (o : Art1_4_Orgaan) (oordeeltInHogerBeroep : Bool) : Bool :=
  art1_4_bestuursrechter o && oordeeltInHogerBeroep

vereist WetAdministratiefrechtelijkeHandhavingVerkeersvoorschriften voor art1_4_lid3_bestuursrechter
  omdat "lid 3: van toepassing, behalve hoofdstuk VIII"

/-- De kantonrechter is bestuursrechter bij een beroep tegen een verkeersboete (hoofdstuk V Wahv), maar niet als het
over de inning gaat (hoofdstuk VIII). -/
example : art1_4_bestuursrechter (.rechterlijkeMacht .rechtbank (.wahv 5)) = true ∧
    art1_4_bestuursrechter (.rechterlijkeMacht .rechtbank (.wahv 8)) = false := by decide

/-- Waar iemand voorziening tegen een besluit vraagt. `O` zijn de bestuursorganen. -/
@[artikel "1:5"]
inductive Art1_5_GevraagdBij (O : Type) where
  | bestuursorgaan (o : O)
  | bestuursrechter
  deriving DecidableEq, Repr

/-- De rechtsmiddelen van art. 1:5. -/
@[artikel "1:5"]
inductive Rechtsmiddel where
  | bezwaar
  | administratiefBeroep
  | beroepBijBestuursrechter
  deriving DecidableEq, Repr

/-- Art. 1:5 lid 1 en 2: bezwaar gaat naar het orgaan dat het besluit nam, administratief beroep naar een ander
bestuursorgaan. Zonder bevoegdheid ingevolge een wettelijk voorschrift is het geen van beide. Voor de bestuursrechter
geeft art. 1:5 zelf geen eis; daarvoor geldt hoofdstuk 8. -/
@[artikel "1:5" 1, artikel "1:5" 2]
def art1_5_rechtsmiddel {O : Type} [DecidableEq O] (genomenDoor : O) (bij : Art1_5_GevraagdBij O)
    (bevoegdheidIngevolgeWet : Bool) : Option Rechtsmiddel :=
  match bij with
  | .bestuursrechter => some .beroepBijBestuursrechter
  | .bestuursorgaan o =>
    if bevoegdheidIngevolgeWet then some (if o = genomenDoor then .bezwaar else .administratiefBeroep) else none

/-- Art. 1:5 lid 3: "beroep" is administratief beroep of beroep bij een bestuursrechter, dus niet bezwaar. -/
@[artikel "1:5" 3]
def art1_5_lid3_beroep : Rechtsmiddel → Bool
  | .administratiefBeroep | .beroepBijBestuursrechter => true
  | .bezwaar => false

/-- Bij het orgaan dat het besluit zelf nam, is een rechtsmiddel nooit "beroep". -/
theorem art1_5_eigenOrgaanNooitBeroep {O : Type} [DecidableEq O] (o : O) (b : Bool) (r : Rechtsmiddel)
    (h : art1_5_rechtsmiddel o (.bestuursorgaan o) b = some r) : art1_5_lid3_beroep r = false := by
  cases b <;> simp [art1_5_rechtsmiddel] at h
  subst h; rfl

end Wetgeving.Awb
