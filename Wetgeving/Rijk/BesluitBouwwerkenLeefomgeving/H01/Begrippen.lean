import Wetgeving.Rijk.Omgevingswet.H01.Begrippen

/-!
# Bbl, art. 1.1 en bijlage I: gebouw en logiesbegrippen

Bron: BWBR0041297, toestand van 18 december 2026.

**Bijlage I bevat geen definitie van "gebouw".** APV 1:1 verwijst daar wel naar ("hetgeen daaronder
wordt verstaan in bijlage I bij het Besluit bouwwerken leefomgeving"). Het begrip staat in bijlage A
bij de Omgevingswet, die ook geldt voor "de daarop berustende bepalingen" (art. 1.1 lid 1 Ow), dus
voor het Bbl. In het Bbl betekent "gebouw" daarom wat de Omgevingswet zegt; zo leest dit model de
verwijzing van de APV.
-/

namespace Wetgeving.BesluitBouwwerkenLeefomgeving

open Wetgeving.Omgevingswet (Constructie Ruimte)

/-- "Gebouw" in het Bbl: de definitie van bijlage A Omgevingswet, die via art. 1.1 lid 1 Ow
doorwerkt. Koppelpunt voor APV 1:1 "gebouw". -/
def bijlageI_gebouw (c : Constructie) (r : Ruimte) : Bool := Omgevingswet.art1_1_gebouw c r

/-- Een gebouw in het Bbl is altijd een bouwwerk in de zin van de Omgevingswet. Dit bewijst de
aanname `Wetgeving.APVNissewaard2020.H1.Bouwsel.samenhangend`. -/
theorem bijlageI_gebouw_is_bouwwerk (c : Constructie) (r : Ruimte)
    (h : bijlageI_gebouw c r = true) : Omgevingswet.art1_1_bouwwerk c = true :=
  Omgevingswet.art1_1_gebouw_is_bouwwerk c r h

/-- Een schuur met wanden en dak is een gebouw; een carport zonder wanden of een hek niet. -/
example :
    let c : Constructie := { constructieVanEnigeOmvang := true, verbondenMetGrond := true,
                             bedoeldOmTerPlaatseTeFunctioneren := true }
    bijlageI_gebouw c ⟨true, true, true⟩ = true ∧ bijlageI_gebouw c ⟨true, true, false⟩ = false :=
  by decide

/-- Gebruiksfuncties waarmee bijlage I onderdeel B de gebouwsoorten afbakent. -/
inductive Gebruiksfunctie where
  /-- Gebruiksfunctie voor het wonen. -/
  | woon
  /-- Gebruiksfunctie voor het bieden van recreatief verblijf of tijdelijk onderdak aan personen. -/
  | logies
  /-- Een functie die ten dienste staat van een andere gebruiksfunctie van dit gebouwdeel. -/
  | neven
  | andere
  deriving DecidableEq, Repr

/-- Bijlage I, logiesverblijf: "voor een enkel persoon of een afzonderlijke groep personen bestemd
gedeelte van een logiesfunctie". -/
def bijlageI_logiesverblijf (f : Gebruiksfunctie) (voorEenPersoonOfGroep : Bool) : Bool :=
  f == .logies && voorEenPersoonOfGroep

/-- Bijlage I, logiesgebouw: "gebouw of gedeelte van een gebouw met alleen logiesfuncties of
nevengebruiksfuncties daarvan, waarin meer dan een logiesverblijf ligt, dat is aangewezen op een
gezamenlijke verkeersroute". -/
def bijlageI_logiesgebouw (functies : List Gebruiksfunctie) (logiesverblijven : Nat)
    (gezamenlijkeVerkeersroute : Bool) : Bool :=
  functies.contains .logies && functies.all (fun f => f == .logies || f == .neven) &&
    decide (1 < logiesverblijven) && gezamenlijkeVerkeersroute

end Wetgeving.BesluitBouwwerkenLeefomgeving
