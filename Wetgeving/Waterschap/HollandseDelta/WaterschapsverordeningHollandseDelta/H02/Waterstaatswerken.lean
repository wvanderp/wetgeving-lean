import Basis.Verwijzing
import Wetgeving.Rijk.Omgevingswet.H01.Begrippen

/-!
# Waterschapsverordening Hollandse Delta, hoofdstuk 1 en 2: waterstaatswerken

Bron: CVDR706094 versie 2 (geldend van 2 januari tot en met 6 juni 2024). Voor APV 2:10 lid 6,
2:11 lid 3, 2:12 lid 3, 2:46 lid 2, 5:24 lid 4 en 5:25 lid 3. De grenzen van de
beperkingengebieden staan in geografische informatieobjecten (bijlage III); of een plaats
daarbinnen ligt is een feit.
-/

namespace Wetgeving.WaterschapsverordeningHollandseDelta

/-- Feiten over een steiger of vlonder (art. 2.2). Afstanden en breedtes in centimeters. -/
@[artikel "2.2"]
structure Art2_2_Steiger where
  inBeperkingengebiedWaterkering : Bool := false
  /-- Afstand tot de perceelgrens die haaks op het water staat. -/
  afstandPerceelgrensCm : Nat
  waterInBeheerBijWaterschap : Bool
  /-- Lid 4: sluit aan op eigendom van de initiatiefnemer of rechthebbende. -/
  sluitAanOpEigendom : Bool
  /-- Lid 5 onder a. -/
  natuurvriendelijkeOever : Bool := false
  /-- Lid 5 onder b. -/
  waterbreedteCm : Nat
  /-- Lid 5 onder c. -/
  specifiekeNatuurdoeleinden : Bool := false
  /-- Lid 5 onder d. -/
  primaireWatergang : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2.2: vergunningplichtige steigers. Voor de andere volstaan een melding, drie weken vooraf
(art. 2.4), en de algemene regels van art. 2.5–2.10. -/
@[artikel "2.2"]
def art2_2_vergunningplicht (s : Art2_2_Steiger) : Bool :=
  s.inBeperkingengebiedWaterkering ||
  decide (s.afstandPerceelgrensCm < if s.waterInBeheerBijWaterschap then 250 else 150) ||
  !s.sluitAanOpEigendom || s.natuurvriendelijkeOever || decide (s.waterbreedteCm < 300) ||
  s.specifiekeNatuurdoeleinden || s.primaireWatergang

/-- Feiten over recreatief gebruik van een object op het water (art. 2.129). -/
@[artikel "2.129"]
structure Art2_129_Gebruik where
  waterHeeftRecreatieveHoofdfunctie : Bool
  verbrandingsmotor : Bool := false
  zeil : Bool := false
  deriving DecidableEq, Repr

/-- Activiteiten bij een waterstaatswerk, voor zover de APV ze raakt. -/
inductive Wateractiviteit where
  /-- Afdeling 2.1. -/
  | steiger (s : Art2_2_Steiger)
  /-- Art. 2.123 lid 1: een werk; `inVrijeRuimte`: in het profiel van vrije ruimte. -/
  | werk (inVrijeRuimte : Bool)
  /-- Art. 2.125 lid 1 onder a: werkzaamheden verrichten. -/
  | werkzaamheden
  /-- Art. 2.125 lid 1 onder b: vaste substanties of voorwerpen leggen, laten staan, vervangen of
  verwijderen. -/
  | voorwerp
  /-- Art. 2.125 lid 2: een waterstaatswerk aanleggen, wijzigen, vervangen of verwijderen. -/
  | waterstaatswerkWijzigen
  /-- Art. 2.129: een object, zoals een vaartuig, recreatief gebruiken. -/
  | recreatiefGebruik (g : Art2_129_Gebruik)
  /-- Een activiteit waarvoor hoofdstuk 2 geen eigen regel geeft, zoals een vrachtschip afmeren. -/
  | andere
  deriving DecidableEq, Repr

/-- Feiten over plaats en activiteit. -/
@[artikel "1.3"]
structure Art1_3_Feiten where
  /-- Art. 1.3, 1.4 en 1.6: binnen het beperkingengebied van een waterstaatswerk. -/
  binnenBeperkingengebied : Bool
  activiteit : Wateractiviteit
  /-- Art. 1.13: door of in opdracht van het waterschap voor het eigen beheer. -/
  beheerWaterschap : Bool := false
  deriving DecidableEq, Repr

/-- **Koppelpunt.** De verordening stelt regels voor deze beperkingengebiedactiviteit bij een
waterstaatswerk. De zorgplicht van art. 1.8 geldt voor elke activiteit met mogelijke gevolgen voor
het watersysteem en paragraaf 2.19.1 voor "alle activiteiten" zonder eigen regeling; het soort
activiteit doet er dus niet toe. -/
@[artikel "1.8"]
def art1_8_art2_124_regelsGesteld (f : Art1_3_Feiten) : Bool := f.binnenBeperkingengebied

/-- De engere lezing: hoofdstuk 2 geeft voor de activiteit een eigen inhoudelijke regel. -/
@[artikel "2.125"]
def art2_125_inhoudelijkeRegels (f : Art1_3_Feiten) : Bool :=
  f.binnenBeperkingengebied && f.activiteit != .andere

/-- Hoofdstuk 2 met art. 1.13: een omgevingsvergunning is nodig. -/
@[artikel "2.125"]
def art2_125_vergunningplicht (f : Art1_3_Feiten) : Bool :=
  f.binnenBeperkingengebied && !f.beheerWaterschap &&
    match f.activiteit with
    | .steiger s => art2_2_vergunningplicht s
    | .werk inVrijeRuimte => inVrijeRuimte
    | .werkzaamheden | .voorwerp | .waterstaatswerkWijzigen => true
    | .recreatiefGebruik g => !g.waterHeeftRecreatieveHoofdfunctie || g.verbrandingsmotor || g.zeil
    | .andere => false

/-- Het beperkingengebied in de beschrijving van de Omgevingswet. -/
@[artikel "1.3"]
def art1_3_gebied {L : Type} (ligtIn : L → Bool) : Omgevingswet.Gebied L :=
  { werk := .waterstaatswerk, aangewezenDoor := .waterschap, regelsVanwegeWerk := true
    ligtIn := ligtIn }

/-- APV 5:24: een steiger die alleen gemeld hoeft te worden, valt wel onder regels van het
waterschap. De gemeentelijke norm wijkt dus ook zonder vergunningplicht. -/
theorem art2_4_gemelde_steiger :
    let f : Art1_3_Feiten :=
      { binnenBeperkingengebied := true
        activiteit := .steiger { afstandPerceelgrensCm := 250, waterInBeheerBijWaterschap := true
                                 sluitAanOpEigendom := true, waterbreedteCm := 300 } }
    art1_8_art2_124_regelsGesteld f = true ∧ art2_125_vergunningplicht f = false := by decide

/-- APV 5:25: de lezingen lopen uiteen voor het afmeren van een beroepsvaartuig. Dat heeft geen
eigen regel in hoofdstuk 2; alleen de zorgplicht en het vangnet gelden. -/
theorem art1_8_afmeren :
    let f : Art1_3_Feiten := { binnenBeperkingengebied := true, activiteit := .andere }
    art1_8_art2_124_regelsGesteld f = true ∧ art2_125_inhoudelijkeRegels f = false := by decide

/-- Een voorwerp op of in het water heeft altijd een vergunning nodig, behalve voor het beheer
door het waterschap zelf. -/
theorem art2_125_voorwerp (b w : Bool) :
    art2_125_vergunningplicht ⟨b, .voorwerp, w⟩ = (b && !w) := by cases b <;> cases w <;> rfl

end Wetgeving.WaterschapsverordeningHollandseDelta
