import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.Grondwet.H03.Samenstelling
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Vormen

/-!
# Wet gemeenschappelijke regelingen, hoofdstuk VIII en IX (art. 93–98): andere deelnemers, en het Rijk

Bron: BWBR0003740, toestand van 12 februari 2025.
<https://wetten.overheid.nl/BWBR0003740/2025-02-12>
-/

namespace Wetgeving.WetGemeenschappelijkeRegelingen

/-! ## Andere lichamen en rechtspersonen (art. 93 en 96) -/

/-- Een deelnemer die geen gemeente, provincie of waterschap is (art. 93 en 96). -/
@[artikel "93", artikel "96"]
inductive AndereDeelnemer where
  /-- a: een ander openbaar lichaam. -/
  | openbaarLichaam (bevoegd : Bool)
  /-- b: een andere rechtspersoon, zoals een stichting; `gemachtigd`: bij koninklijk besluit; `inStaatscourant`: dat besluit staat in de Staatscourant. -/
  | rechtspersoon (bevoegd gemachtigd inStaatscourant : Bool)
  deriving DecidableEq, Repr

/-- Art. 93 en 96: mag deze deelnemer meedoen? Hij moet er overigens toe bevoegd zijn, en een rechtspersoon heeft een machtiging bij koninklijk besluit nodig. -/
@[artikel "93", artikel "96"]
def AndereDeelnemer.mag : AndereDeelnemer → Bool
  | .openbaarLichaam b => b
  | .rechtspersoon b g s => b && g && s

/-- **Een stichting kan niet zomaar in een gemeenschappelijke regeling stappen**: zonder koninklijk besluit in de Staatscourant mag het niet. Een ander openbaar lichaam heeft dat niet nodig. -/
theorem andereDeelnemer_eisen (b g s : Bool) : (AndereDeelnemer.rechtspersoon b g s).mag = (b && g && s) ∧ (AndereDeelnemer.openbaarLichaam b).mag = b := ⟨rfl, rfl⟩

/-- Art. 93, 96 en 98: het hoofdstuk dat overeenkomstig geldt. Doen er genoeg overheden mee, dan I tot en met VII (art. 95). Doet er maar één mee, dan kan het toch, met minstens één andere deelnemer; dan geldt
hoofdstuk I, II of III (art. 98). -/
@[artikel "93", artikel "95", artikel "96", artikel "98"]
def hoofdstukMet (d : Deelnemers) (anderen : List AndereDeelnemer) : Option Hoofdstuk :=
  if !anderen.all (·.mag) then none
  else match d.hoofdstuk with
    | some h => some h
    | none => if anderen.isEmpty then none else
      if d == { gemeenten := 1 } then some .gemeenten else if d == { provincies := 1 } then some .provincies else if d == { waterschappen := 1 } then some .waterschappen else none

/-- **Eén gemeente kan met een stichting een regeling treffen, maar Bonaire kan dat niet.** Zonder andere deelnemer blijft het bij twee of meer overheden. -/
theorem hoofdstukMet_een : let s : AndereDeelnemer := .rechtspersoon true true true
    [⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩].map (hoofdstukMet · [s]) = [some .gemeenten, some .provincies, some .waterschappen, none] ∧ hoofdstukMet ⟨1, 0, 0, 0⟩ [] = none ∧
    hoofdstukMet ⟨1, 0, 0, 0⟩ [.rechtspersoon true false true] = none ∧ hoofdstukMet ⟨1, 1, 0, 0⟩ [s] = some .gemeentenProvincies ∧ hoofdstukMet ⟨2, 0, 0, 0⟩ [s, .openbaarLichaam false] = none := by decide

/-- Zonder andere deelnemers verandert er niets. -/
theorem hoofdstukMet_leeg (d : Deelnemers) : hoofdstukMet d [] = d.hoofdstuk := by unfold hoofdstukMet; cases d.hoofdstuk <;> rfl

/-- Art. 96, aanhef: welke organen van de ene overheid zo'n regeling treffen: raad en college. De burgemeester staat er niet bij, anders dan in art. 1. -/
@[artikel "96"]
def Orgaan.magAlleenMetAnderen (o : Orgaan) : Bool := o != .voorzitter

/-- **Een burgemeester kan wel met een andere burgemeester samenwerken, maar niet in zijn eentje met een stichting.** -/
theorem burgemeester_nietAlleen (o : Orgaan) : o.magAlleenMetAnderen = false ↔ o = Orgaan.vanGemeente .burgemeester := by cases o <;> decide

/-- Hoe streng een bepaling voor een deelnemer geldt (art. 95 en 98). -/
@[artikel "95", artikel "98"]
inductive Toepassing where
  | overeenkomstig
  /-- "zoveel mogelijk van overeenkomstige toepassing". -/
  | zoveelMogelijk
  deriving DecidableEq, Repr

/-- Art. 95 en 98: voor andere rechtspersonen en het Rijk gelden de regels alleen "zoveel mogelijk"; voor andere openbare lichamen (`none`: het Rijk) gewoon overeenkomstig. -/
@[artikel "95", artikel "98"]
def toepassingVoor : Option AndereDeelnemer → Toepassing
  | some (.openbaarLichaam _) => .overeenkomstig
  | _ => .zoveelMogelijk

/-- Een stichting heeft geen raad die toestemming kan geven; daarom de ruimte. -/
theorem toepassing_ruimte (a b c : Bool) : toepassingVoor (some (.openbaarLichaam a)) = .overeenkomstig ∧ toepassingVoor (some (.rechtspersoon a b c)) = .zoveelMogelijk ∧ toepassingVoor none = .zoveelMogelijk := ⟨rfl, rfl, rfl⟩

/-! ## Het Rijk doet mee (art. 94 en 97) -/

/-- Een besluit van een minister om vanwege het Rijk mee te doen (art. 94 en 97). -/
@[artikel "94" 1, artikel "94" 2, artikel "97" 1, artikel "97" 2]
structure Rijksdeelneming where
  /-- Lid 1: het besluit is van de betrokken minister. -/
  vanBetrokkenMinister : Bool
  /-- Lid 1: het regelt de gevolgen van de deelneming. -/
  regeltGevolgen : Bool
  vorm : Vorm
  /-- Lid 2: aan beide kamers overgelegd op deze dag. -/
  overgelegd : Option Dag := none
  /-- Lid 2: de wens om het bij wet te regelen is geuit door of namens een kamer. -/
  wensKamer : Option Dag := none
  /-- Lid 2: hetzelfde door zoveel leden van een kamer. -/
  wensLeden : Option (Grondwet.Kamer × Nat × Dag) := none
  /-- De dag waarop het besluit volgens de minister ingaat. -/
  ingang : Dag
  deriving DecidableEq, Repr

/-- Art. 94 lid 2 en 97 lid 2: moet het besluit langs de Staten-Generaal? Bij een regeling met een bevoegdheid "als bedoeld in artikel 8": ook een centrumregeling, niet bij losse afspraken. -/
@[artikel "94" 2, artikel "97" 2]
def Rijksdeelneming.voorhang (r : Rijksdeelneming) : Bool := r.vorm != .geen

/-- Art. 94 lid 2 en 97 lid 2: de laatste dag van de vier weken. -/
@[artikel "94" 2, artikel "97" 2]
def Rijksdeelneming.eindeVoorhang (r : Rijksdeelneming) : Option Dag := r.overgelegd.bind (AlgemeneTermijnenwet.einddag · (.weken 4))

/-- Art. 94 lid 2 en 97 lid 2: is binnen de termijn gevraagd om een wet? Door een kamer, of door "ten minste een vijfde van het grondwettelijk aantal leden". -/
@[artikel "94" 2, artikel "97" 2]
def Rijksdeelneming.wetGevraagd (r : Rijksdeelneming) : Bool :=
  r.eindeVoorhang.any fun e => r.wensKamer.any (fun w => decide (w ≤ e)) || r.wensLeden.any fun (k, n, w) => decide (Grondwet.art51_leden k ≤ 5 * n) && decide (w ≤ e)

/-- Art. 94 en 97: doet het Rijk op dag `d` mee op grond van dit besluit? -/
@[artikel "94" 1, artikel "94" 2, artikel "97" 1, artikel "97" 2]
def Rijksdeelneming.werkt (r : Rijksdeelneming) (d : Dag) : Bool :=
  r.vanBetrokkenMinister && r.regeltGevolgen && decide (r.ingang ≤ d) && (!r.voorhang || (r.eindeVoorhang.any (fun e => decide (e < r.ingang)) && !r.wetGevraagd))

/-- Een besluit van 1 september 2026 over een openbaar lichaam, dat op 1 oktober ingaat. -/
def voorbeelddeelneming : Rijksdeelneming where
  vanBetrokkenMinister := true
  regeltGevolgen := true
  vorm := .openbaarLichaam
  overgelegd := some (Datum.nr ⟨2026, 9, 1⟩)
  ingang := Datum.nr ⟨2026, 10, 1⟩

/-- **Dertig Kamerleden of vijftien senatoren kunnen een wet afdwingen** voordat het Rijk meedoet aan een openbaar lichaam. Eén minder is te weinig, en na vier weken is het te laat. -/
theorem rijk_eenVijfde : let r := voorbeelddeelneming; let d := Datum.nr ⟨2026, 10, 1⟩
    r.werkt d = true ∧ r.eindeVoorhang = some (Datum.nr ⟨2026, 9, 29⟩) ∧ { r with wensLeden := some (.tweede, 30, Datum.nr ⟨2026, 9, 29⟩) }.werkt d = false ∧ { r with wensLeden := some (.tweede, 29, Datum.nr ⟨2026, 9, 29⟩) }.werkt d = true ∧
    { r with wensLeden := some (.eerste, 15, Datum.nr ⟨2026, 9, 2⟩) }.werkt d = false ∧ { r with wensLeden := some (.eerste, 14, Datum.nr ⟨2026, 9, 2⟩) }.werkt d = true ∧ { r with wensKamer := some (Datum.nr ⟨2026, 9, 29⟩) }.werkt d = false ∧
    { r with wensKamer := some (Datum.nr ⟨2026, 9, 30⟩) }.werkt d = true ∧ { r with wensLeden := some (.tweede, 30, Datum.nr ⟨2026, 9, 30⟩) }.werkt d = true := by decide +kernel

/-- Elke eis telt: de betrokken minister, de gevolgen geregeld, overgelegd, en pas na vier weken. Bij losse afspraken is de weg langs de kamers niet nodig, bij een centrumregeling wel. -/
theorem rijk_elkeEis : let r := voorbeelddeelneming; let d := Datum.nr ⟨2026, 10, 1⟩
    { r with vanBetrokkenMinister := false }.werkt d = false ∧ { r with regeltGevolgen := false }.werkt d = false ∧ { r with overgelegd := none }.werkt d = false ∧ { r with vorm := .geen, overgelegd := none }.werkt d = true ∧
    { r with vorm := .centrum, overgelegd := none }.werkt d = false ∧ { r with ingang := Datum.nr ⟨2026, 9, 29⟩ }.werkt d = false ∧ { r with ingang := Datum.nr ⟨2026, 9, 30⟩ }.werkt d = true ∧ r.werkt (d - 1) = false := by decide +kernel

end Wetgeving.WetGemeenschappelijkeRegelingen
