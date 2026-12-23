import Basis.Verwijzing
import Wetgeving.Rijk.Winkeltijdenwet.H01.Verboden

/-!
# Vrijstellingenbesluit Winkeltijdenwet, art. 1–9

Bron: BWBR0007953, toestand 4 juli 2015 (`BWBR0007953_2015-07-04_0.xml` uit de BWB-repository),
geldend op de peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0007953/2024-02-09>

Het besluit berust op art. 8 Winkeltijdenwet. Art. 10–22 zijn vervallen. Voor de APV telt alleen de
vrijstelling van winkels (Wtw art. 2 lid 1); de vrijstellingen van Wtw art. 2 lid 2 (verkoop
buiten een winkel) staan er voor de volledigheid bij.
-/

namespace Wetgeving.VrijstellingenbesluitWinkeltijdenwet

/-- De feiten over een winkel die art. 2–9 gebruiken. "Plegen te worden verkocht" en "grotendeels"
zijn feitelijke vaststellingen. -/
structure Winkelfeiten where
  /-- Art. 2. -/
  apotheek : Bool := false
  /-- Art. 3 lid 1: in of op het terrein van een ziekenhuis of verpleeghuis. -/
  bijZiekenhuisOfVerpleeghuis : Bool := false
  /-- Art. 3 lid 1: hoofdzakelijk eet- en drinkwaren, prentbriefkaarten, bladen, bloemen en
  planten. -/
  hoofdzakelijkZiekenhuisassortiment : Bool := false
  /-- Art. 4 lid 1: station in de zin van art. 26 lid 3 Spoorwegwet. -/
  inStation : Bool := false
  /-- Art. 5 lid 1: luchtvaartterrein, opengesteld voor intercontinentaal verkeer. -/
  intercontinentaleLuchthaven : Bool := false
  /-- Art. 6: in een benzinestation, met de omzet grotendeels uit brandstof, smeermiddelen en
  voertuigbenodigdheden. -/
  benzinestationMetVoertuigomzet : Bool := false
  /-- Art. 7: in een restaurant aan een autosnelweg, met de omzet grotendeels uit maaltijden,
  dranken en logies. -/
  wegrestaurantMetHorecaomzet : Bool := false
  /-- Art. 7a: combinatie van art. 6 en 7 aan een autosnelweg, met de omzet grotendeels uit het
  totaal van beide. -/
  combinatieAanAutosnelweg : Bool := false
  /-- Art. 8 lid 1: hoofdzakelijk goederen voor de beroepsscheepvaart. -/
  hoofdzakelijkBeroepsscheepvaart : Bool := false
  /-- Art. 9 lid 1: hoofdzakelijk nieuwsbladen en tijdschriften. -/
  hoofdzakelijkNieuwsbladen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2–9, telkens lid 1: de winkel is vrijgesteld van de verboden van Wtw art. 2 lid 1. -/
@[artikel "2", artikel "3", artikel "4", artikel "5", artikel "6", artikel "7", artikel "7a", artikel "8", artikel "9"]
def art2_9_winkelVrijgesteld (w : Winkelfeiten) : Bool :=
  w.apotheek || (w.bijZiekenhuisOfVerpleeghuis && w.hoofdzakelijkZiekenhuisassortiment) ||
    w.inStation || w.intercontinentaleLuchthaven || w.benzinestationMetVoertuigomzet ||
    w.wegrestaurantMetHorecaomzet || w.combinatieAanAutosnelweg ||
    w.hoofdzakelijkBeroepsscheepvaart || w.hoofdzakelijkNieuwsbladen

/-- De vrijstelling geldt voor de verboden van Wtw art. 2 lid 1 en op elk tijdstip. -/
@[artikel "2", artikel "9"]
def art2_9_vrijstelling (w : Winkelfeiten) : Winkeltijdenwet.Verbod → Winkeltijdenwet.Tijdstip → Bool
  | .lid2, _ => false
  | _, _ => art2_9_winkelVrijgesteld w

/-- Een vrijgestelde winkel hoeft volgens de Winkeltijdenwet nooit dicht. -/
theorem vrijgesteld_nooitGesloten (w : Winkelfeiten) (h : art2_9_winkelVrijgesteld w = true)
    (t : Winkeltijdenwet.Tijdstip) :
    Winkeltijdenwet.art2_lid1_overtreding (art2_9_vrijstelling w) (fun _ _ => false) t = false := by
  simp [Winkeltijdenwet.art2_lid1_overtreding, Winkeltijdenwet.art2_lid1_verboden,
    art2_9_vrijstelling, h]

/-- Verkoop buiten een winkel, voor art. 3 lid 2, 4 lid 2, 5 lid 2, 8 lid 2 en 9 lid 2. -/
inductive Buitenverkoop where
  | ziekenhuisassortimentBijZiekenhuis
  /-- Bloemen en planten in een station of binnen 100 meter daarvan. -/
  | bloemenBijStation (afstandMeter : Nat)
  | opIntercontinentaleLuchthaven
  | voorBeroepsscheepvaart
  | nieuwsbladenEnTijdschriften
  | overig
  deriving DecidableEq, Repr

/-- Vrijstelling van Wtw art. 2 lid 2. -/
def buitenverkoopVrijgesteld : Buitenverkoop → Bool
  | .bloemenBijStation m => decide (m ≤ 100)
  | .overig => false
  | _ => true

end Wetgeving.VrijstellingenbesluitWinkeltijdenwet
