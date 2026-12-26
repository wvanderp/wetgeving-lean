import Basis.Verwijzing
import Wetgeving.Rijk.Omgevingswet.H01.Begrippen

/-!
# Waterschapsverordening Hollandse Delta, hoofdstuk 5: activiteiten bij wegen

Bron: CVDR706094 versie 11 (geldend vanaf 21 augustus 2026). Voor APV 2:10 lid 6,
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
  (art. 5.50 lid 2): art. 5.49 zondert alleen de afdelingen 5.1–5.7 uit. `easypath`: verharding waarvoor een vergunning nodig is (art. 5.42). -/
  | verhardingHerstellen (easypath : Bool)
  /-- Art. 5.51 lid 1: een voertuig of aanhanger stallen. -/
  | stallen
  /-- Art. 5.53 lid 1: gesloten erfverharding aanleggen of behouden. -/
  | erfverharding
  /-- Art. 5.50 lid 1: de weg gebruiken in strijd met het doel ervan (oordeel over de feiten). -/
  | gebruikInStrijdMetDoel
  /-- Art. 5.50 lid 2: een weg aanleggen of veranderen. -/
  | wegAanleggenOfVeranderen
  /-- Art. 5.50 lid 3: een werk aanbrengen, houden, veranderen of verwijderen. -/
  | werk
  /-- Art. 5.50 lid 4: stoffen, modder, voorwerpen of dieren aanbrengen of hebben. -/
  | stoffenVoorwerpenOfDieren
  /-- Gebruik dat hoofdstuk 5 niet regelt, zoals gewoon verkeer. -/
  | andere
  deriving DecidableEq, Repr

/-- Feiten over plaats en activiteit. -/
@[artikel "5.49"]
structure Art5_49_Feiten where
  /-- Art. 1.5: binnen het beperkingengebied weg. -/
  binnenBeperkingengebied : Bool
  activiteit : Wegactiviteit
  /-- Art. 1.14: door of in opdracht van het waterschap voor het eigen beheer. -/
  beheerWaterschap : Bool := false
  deriving DecidableEq, Repr

/-- **Koppelpunt.** De verordening stelt regels voor deze beperkingengebiedactiviteit bij een weg. Sinds 10 augustus 2026 beschermt de zorgplicht van art.
1.8 ook "enig waterstaatswerk of weg", niet meer alleen het watersysteem. Het soort activiteit doet er dus niet meer toe, net als bij waterstaatswerken en
provinciale wegen. -/
@[artikel "1.8", artikel "5.49"]
def art1_8_art5_49_regelsGesteld (f : Art5_49_Feiten) : Bool := f.binnenBeperkingengebied

/-- De engere lezing: hoofdstuk 5 geeft voor de activiteit een eigen inhoudelijke regel. -/
@[artikel "5.49"]
def art5_49_inhoudelijkeRegels (f : Art5_49_Feiten) : Bool :=
  f.binnenBeperkingengebied && f.activiteit != .andere

/-- Art. 5.51 lid 1: stallen "is niet toegestaan". Een vergunning kan niet; alleen het waterschap zelf is uitgezonderd, en dan nog alleen van een
vergunning- of meldplicht (art. 1.14), dus niet van dit verbod. -/
@[artikel "5.51" 1]
def art5_51_lid1_verboden (f : Art5_49_Feiten) : Bool := f.binnenBeperkingengebied && f.activiteit == .stallen

/-- Hoofdstuk 5 met art. 1.14: een omgevingsvergunning is nodig. Herstel van
verharding kent alleen bij easypath een vergunningplicht, en verder een informatieplicht en algemene regels. Stallen is altijd verboden. -/
@[artikel "5.50"]
def art5_50_vergunningplicht (f : Art5_49_Feiten) : Bool :=
  art5_49_inhoudelijkeRegels f && !f.beheerWaterschap &&
    match f.activiteit with
    | .uitwegMaken u => art5_12_vergunningplicht u
    | .verhardingHerstellen easypath => easypath
    | .stallen | .andere => false
    | _ => true

/-- **Een caravan stallen langs een waterschapsweg kan niet met een vergunning worden geregeld.** Het is verboden, zonder uitweg. -/
theorem art5_51_geenVergunning (b w : Bool) :
    art5_51_lid1_verboden ⟨b, .stallen, w⟩ = b ∧ art5_50_vergunningplicht ⟨b, .stallen, w⟩ = false := by
  cases b <;> cases w <;> decide

/-- Gewone klinkers of asfalt herstellen kan zonder vergunning, easypath niet (art. 5.42). -/
theorem art5_42_easypath (e : Bool) : art5_50_vergunningplicht ⟨true, .verhardingHerstellen e, false⟩ = e := by cases e <;> rfl

/-- Wie over de berm van een waterschapsweg rijdt, valt sinds augustus 2026 onder de zorgplicht, maar niet onder een eigen regel van hoofdstuk 5. -/
theorem art1_8_bermRijden :
    art1_8_art5_49_regelsGesteld ⟨true, .andere, false⟩ = true ∧ art5_49_inhoudelijkeRegels ⟨true, .andere, false⟩ = false := by decide

/-- De engere lezing omvat nooit meer dan het koppelpunt. -/
theorem art5_49_inhoudelijk_regelsGesteld (f : Art5_49_Feiten) (h : art5_49_inhoudelijkeRegels f = true) : art1_8_art5_49_regelsGesteld f = true := by
  simp only [art5_49_inhoudelijkeRegels, Bool.and_eq_true] at h; exact h.1

/-- Het beperkingengebied in de beschrijving van de Omgevingswet. -/
@[artikel "1.5"]
def art1_5_gebied {L : Type} (ligtIn : L → Bool) : Omgevingswet.Gebied L :=
  { werk := .weg, aangewezenDoor := .waterschap, regelsVanwegeWerk := true, ligtIn := ligtIn }

/-- APV 2:12: een eerste uitweg van 3,5 meter breed op ruime afstand hoeft langs een waterschapsweg
alleen gemeld te worden. De gemeentelijke vergunning is er evenmin nodig (2:12 lid 3). -/
theorem art5_14_gemelde_uitweg :
    let f : Art5_49_Feiten :=
      { binnenBeperkingengebied := true
        activiteit := .uitwegMaken { breedteCm := 350, afstandCm := 500 } }
    art1_8_art5_49_regelsGesteld f = true ∧ art5_50_vergunningplicht f = false := by decide

/-- Een tweede uitweg is hier altijd vergunningplichtig; APV 2:12 lid 2 onder d weigert haar alleen
als zij ten koste gaat van parkeerplaats of groen. -/
theorem art5_12_lid2_tweede_uitweg (u : Art5_12_Uitweg) (h : u.alOntsloten = true) :
    art5_12_vergunningplicht u = true := by simp [art5_12_vergunningplicht, h]

/-- APV 2:64 lid 4: bijenkasten in de berm van een waterschapsweg vallen onder "dieren hebben" en
hebben daar een omgevingsvergunning nodig. -/
example : art5_50_vergunningplicht ⟨true, .stoffenVoorwerpenOfDieren, false⟩ = true := by decide

end Wetgeving.WaterschapsverordeningHollandseDelta
