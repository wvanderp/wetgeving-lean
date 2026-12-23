import Basis.Verwijzing
import Wetgeving.Rijk.Omgevingswet.H01.Begrippen

/-!
# Waterschapsverordening Hollandse Delta, hoofdstuk 5: activiteiten bij wegen

Bron: CVDR706094 versie 2 (geldend van 2 januari tot en met 6 juni 2024). Voor APV 2:10 lid 6,
2:11 lid 3, 2:12 lid 3, 2:46 lid 2 en 2:64 lid 4. Het beperkingengebied weg staat op een kaart
(art. 1.5, bijlage III); de ligging is een feit.
-/

namespace Wetgeving.WaterschapsverordeningHollandseDelta

/-- Waarvoor een uitweg dient (art. 5.12 lid 4). -/
inductive Perceelsoort where
  | landbouw
  /-- Bedrijf waar grote voertuigen voor de gewone bedrijfsvoering in en uit moeten. -/
  | bedrijfMetGroteVoertuigen
  | overig
  deriving DecidableEq, Repr

/-- Art. 5.12 lid 4: de grootste breedte zonder vergunning, in centimeters. -/
@[artikel "5.12" 4]
def art5_12_lid4_maxBreedteCm : Perceelsoort → Nat
  | .landbouw => 800
  | .bedrijfMetGroteVoertuigen => 450
  | .overig => 350

/-- Feiten over het maken van een uitweg (art. 5.12). -/
@[artikel "5.12"]
structure Art5_12_Uitweg where
  inBeperkingengebiedWaterkering : Bool := false
  /-- Lid 2: het kadastrale perceel heeft al een uitweg. -/
  alOntsloten : Bool := false
  /-- Lid 3: sluit aan op een erftoegangsweg type 1 of 2. -/
  opErftoegangsweg : Bool := true
  perceel : Perceelsoort := .overig
  breedteCm : Nat
  /-- Lid 5: afstand tot uitwegen, bochten, kruisingen en zebrapaden. -/
  afstandCm : Nat
  /-- Lid 6: het zicht op de weg is binnen 5 meter naar beide kanten gehinderd. -/
  zichtGehinderd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 5.12: vergunningplichtige uitwegen. Voor de andere volstaan een melding, drie weken
vooraf (art. 5.14), en de algemene regels van art. 5.15 en 5.16. -/
@[artikel "5.12"]
def art5_12_vergunningplicht (u : Art5_12_Uitweg) : Bool :=
  u.inBeperkingengebiedWaterkering || u.alOntsloten || !u.opErftoegangsweg ||
    decide (art5_12_lid4_maxBreedteCm u.perceel < u.breedteCm) || decide (u.afstandCm < 500) ||
    u.zichtGehinderd

/-- Activiteiten bij een weg, voor zover de APV ze raakt. -/
inductive Wegactiviteit where
  /-- Afdeling 5.3. -/
  | uitwegMaken (u : Art5_12_Uitweg)
  /-- Art. 5.6 lid 6: standplaats met een voertuig, kraam of tent voor verblijf of verkoop. -/
  | standplaats
  /-- Afdeling 5.5: beplanting aanbrengen, hebben, onderhouden of verwijderen. -/
  | beplanting
  /-- Afdeling 5.8: opgebroken wegverharding herstellen. Het opbreken zelf verandert de weg
  (art. 5.46 lid 2): art. 5.45 zondert alleen de afdelingen 5.1–5.7 uit. -/
  | verhardingHerstellen
  /-- Art. 5.46 lid 1: de weg gebruiken in strijd met het doel ervan (oordeel over de feiten). -/
  | gebruikInStrijdMetDoel
  /-- Art. 5.46 lid 2: een weg aanleggen of veranderen. -/
  | wegAanleggenOfVeranderen
  /-- Art. 5.46 lid 3: een werk aanbrengen, houden, veranderen of verwijderen. -/
  | werk
  /-- Art. 5.46 lid 4: stoffen, modder, voorwerpen of dieren aanbrengen of hebben. -/
  | stoffenVoorwerpenOfDieren
  /-- Gebruik dat hoofdstuk 5 niet regelt, zoals gewoon verkeer. -/
  | andere
  deriving DecidableEq, Repr

/-- Feiten over plaats en activiteit. -/
@[artikel "5.45"]
structure Art5_45_Feiten where
  /-- Art. 1.5: binnen het beperkingengebied weg. -/
  binnenBeperkingengebied : Bool
  activiteit : Wegactiviteit
  /-- Art. 1.13: door of in opdracht van het waterschap voor het eigen beheer. -/
  beheerWaterschap : Bool := false
  deriving DecidableEq, Repr

/-- **Koppelpunt.** De verordening stelt regels voor deze beperkingengebiedactiviteit bij een weg.
Anders dan bij waterstaatswerken vangt de zorgplicht van art. 1.8 hier niets op: die beschermt
alleen het watersysteem. De activiteit moet dus zelf in hoofdstuk 5 geregeld zijn. -/
@[artikel "5.45"]
def art5_45_regelsGesteld (f : Art5_45_Feiten) : Bool :=
  f.binnenBeperkingengebied && f.activiteit != .andere

/-- Hoofdstuk 5 met art. 1.13: een omgevingsvergunning is nodig. Herstel van
verharding kent geen vergunningplicht, alleen een informatieplicht en algemene regels. -/
@[artikel "5.46"]
def art5_46_vergunningplicht (f : Art5_45_Feiten) : Bool :=
  art5_45_regelsGesteld f && !f.beheerWaterschap &&
    match f.activiteit with
    | .uitwegMaken u => art5_12_vergunningplicht u
    | .verhardingHerstellen | .andere => false
    | _ => true

/-- Het beperkingengebied in de beschrijving van de Omgevingswet. -/
@[artikel "1.5"]
def art1_5_gebied {L : Type} (ligtIn : L → Bool) : Omgevingswet.Gebied L :=
  { werk := .weg, aangewezenDoor := .waterschap, regelsVanwegeWerk := true, ligtIn := ligtIn }

/-- APV 2:12: een eerste uitweg van 3,5 meter breed op ruime afstand hoeft langs een waterschapsweg
alleen gemeld te worden. De gemeentelijke vergunning is er evenmin nodig (2:12 lid 3). -/
theorem art5_14_gemelde_uitweg :
    let f : Art5_45_Feiten :=
      { binnenBeperkingengebied := true
        activiteit := .uitwegMaken { breedteCm := 350, afstandCm := 500 } }
    art5_45_regelsGesteld f = true ∧ art5_46_vergunningplicht f = false := by decide

/-- Een tweede uitweg is hier altijd vergunningplichtig; APV 2:12 lid 2 onder d weigert haar alleen
als zij ten koste gaat van parkeerplaats of groen. -/
theorem art5_12_lid2_tweede_uitweg (u : Art5_12_Uitweg) (h : u.alOntsloten = true) :
    art5_12_vergunningplicht u = true := by simp [art5_12_vergunningplicht, h]

/-- APV 2:64 lid 4: bijenkasten in de berm van een waterschapsweg vallen onder "dieren hebben" en
hebben daar een omgevingsvergunning nodig. -/
example : art5_46_vergunningplicht ⟨true, .stoffenVoorwerpenOfDieren, false⟩ = true := by decide

end Wetgeving.WaterschapsverordeningHollandseDelta
