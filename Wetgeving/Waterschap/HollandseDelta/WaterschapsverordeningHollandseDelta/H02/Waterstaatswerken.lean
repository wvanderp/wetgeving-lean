import Basis.Verwijzing
import Basis.Kalender
import Wetgeving.Rijk.Omgevingswet.H01.Begrippen

/-!
# Waterschapsverordening Hollandse Delta, hoofdstuk 1 en 2: waterstaatswerken

Bron: CVDR706094 versie 11 (geldend vanaf 21 augustus 2026). Voor APV 2:10 lid 6,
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

/-- Feiten over recreatief gebruik van een object op het water (art. 2.132). -/
@[artikel "2.132"]
structure Art2_132_Gebruik where
  /-- Onder a, omgekeerd. -/
  waterHeeftRecreatieveHoofdfunctie : Bool
  /-- Onder b: een vaartuig met een motor, "zoals een elektromotor of verbrandingsmotor". Tot 10 augustus 2026 telde alleen een verbrandingsmotor. -/
  motor : Bool := false
  /-- Onder c. -/
  zeil : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2.132 onder a–c: recreatief gebruik met vergunningplicht. -/
@[artikel "2.132"]
def art2_132_vergunningplicht (g : Art2_132_Gebruik) : Bool := !g.waterHeeftRecreatieveHoofdfunctie || g.motor || g.zeil

/-- Activiteiten bij een waterstaatswerk, voor zover de APV ze raakt. -/
inductive Wateractiviteit where
  /-- Afdeling 2.1. -/
  | steiger (s : Art2_2_Steiger)
  /-- Art. 2.126 lid 1: een werk. Tot 10 augustus 2026 was alleen een werk in het profiel van vrije ruimte vergunningplichtig. -/
  | werk
  /-- Art. 2.159: een bouwwerk. -/
  | bouwwerk
  /-- Art. 2.128 lid 1 onder a: werkzaamheden verrichten. -/
  | werkzaamheden
  /-- Art. 2.128 lid 1 onder b: vaste substanties of voorwerpen leggen, laten staan, vervangen of
  verwijderen. -/
  | voorwerp
  /-- Art. 2.128 lid 2: een waterstaatswerk aanleggen, wijzigen, vervangen of verwijderen. -/
  | waterstaatswerkWijzigen
  /-- Art. 2.132: een object, zoals een vaartuig, recreatief gebruiken. -/
  | recreatiefGebruik (g : Art2_132_Gebruik)
  /-- Een activiteit waarvoor hoofdstuk 2 geen eigen regel geeft, zoals een vrachtschip afmeren. -/
  | andere
  deriving DecidableEq, Repr

/-- Feiten over plaats en activiteit. -/
@[artikel "1.3"]
structure Art1_3_Feiten where
  /-- Art. 1.3, 1.4 en 1.6: binnen het beperkingengebied van een waterstaatswerk. -/
  binnenBeperkingengebied : Bool
  activiteit : Wateractiviteit
  /-- Art. 1.14: door of in opdracht van het waterschap voor het eigen beheer. -/
  beheerWaterschap : Bool := false
  deriving DecidableEq, Repr

/-- **Koppelpunt.** De verordening stelt regels voor deze beperkingengebiedactiviteit bij een
waterstaatswerk. De zorgplicht van art. 1.8 geldt voor elke activiteit met mogelijke gevolgen voor
het watersysteem of een waterstaatswerk en paragraaf 2.19.1 voor "alle activiteiten" zonder eigen regeling; het soort
activiteit doet er dus niet toe. -/
@[artikel "1.8", artikel "2.127"]
def art1_8_art2_127_regelsGesteld (f : Art1_3_Feiten) : Bool := f.binnenBeperkingengebied

/-- De engere lezing: hoofdstuk 2 geeft voor de activiteit een eigen inhoudelijke regel. -/
@[artikel "2.128"]
def art2_128_inhoudelijkeRegels (f : Art1_3_Feiten) : Bool :=
  f.binnenBeperkingengebied && f.activiteit != .andere

/-- Hoofdstuk 2 met art. 1.14: een omgevingsvergunning is nodig. **Interpretatie:** voor een steiger gaat art. 2.2 voor op het vangnet van art. 2.126; zie
`art2_126_steiger`. -/
@[artikel "2.126", artikel "2.128", artikel "2.159"]
def art2_128_vergunningplicht (f : Art1_3_Feiten) : Bool :=
  f.binnenBeperkingengebied && !f.beheerWaterschap &&
    match f.activiteit with
    | .steiger s => art2_2_vergunningplicht s
    | .werk | .bouwwerk | .werkzaamheden | .voorwerp | .waterstaatswerkWijzigen => true
    | .recreatiefGebruik g => art2_132_vergunningplicht g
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
    art1_8_art2_127_regelsGesteld f = true ∧ art2_128_vergunningplicht f = false := by decide

/-- APV 5:25: de lezingen lopen uiteen voor het afmeren van een beroepsvaartuig. Dat heeft geen
eigen regel in hoofdstuk 2; alleen de zorgplicht en het vangnet gelden. -/
theorem art1_8_afmeren :
    let f : Art1_3_Feiten := { binnenBeperkingengebied := true, activiteit := .andere }
    art1_8_art2_127_regelsGesteld f = true ∧ art2_128_inhoudelijkeRegels f = false := by decide

/-- Een voorwerp op of in het water heeft altijd een vergunning nodig, behalve voor het beheer
door het waterschap zelf. -/
theorem art2_128_voorwerp (b w : Bool) :
    art2_128_vergunningplicht ⟨b, .voorwerp, w⟩ = (b && !w) := by cases b <;> cases w <;> rfl

/-- **Bevinding: letterlijk is sinds 10 augustus 2026 elke steiger vergunningplichtig.** Art. 2.126 lid 1 verbiedt elk werk zonder vergunning en zondert
steigers niet uit. Dan heeft art. 2.4, dat voor kleine steigers een melding vraagt, geen betekenis meer. De toelichting noemt afdeling 2.18 een vangnet;
daarom volgen wij voor steigers art. 2.2. -/
theorem art2_126_steiger :
    let s : Art2_2_Steiger :=
      { afstandPerceelgrensCm := 250, waterInBeheerBijWaterschap := true, sluitAanOpEigendom := true, waterbreedteCm := 300 }
    art2_128_vergunningplicht ⟨true, .steiger s, false⟩ = false ∧ art2_128_vergunningplicht ⟨true, .werk, false⟩ = true := by decide

/-- **Alleen wie peddelt of roeit, vaart op water van het waterschap zonder vergunning**, en dan alleen waar recreatie de hoofdfunctie is. Een elektrische
sloep heeft er sinds 10 augustus 2026 ook een nodig. -/
theorem art2_132_vrijVaren (g : Art2_132_Gebruik) (b : Bool) :
    art2_128_vergunningplicht ⟨true, .recreatiefGebruik g, b⟩ = false ↔
      b = true ∨ (g.waterHeeftRecreatieveHoofdfunctie = true ∧ g.motor = false ∧ g.zeil = false) := by
  rcases g with ⟨r, m, z⟩; cases b <;> cases r <;> cases m <;> cases z <;> decide

/-! ## Art. 7.1: overgangsrecht -/

/-- Art. 7.4: de verordening trad in werking op 2 januari 2024. -/
@[artikel "7.4"]
def art7_4_inwerkingtreding : Datum := ⟨2024, 1, 2⟩

/-- Art. 7.1 lid 4: wie iets al rechtmatig zonder vergunning deed, en op dezelfde manier doorgaat, heeft twee jaar lang een vergunning van rechtswege als
"bij de inwerkingtreding van deze verordening" een vergunningplicht ging gelden. -/
@[artikel "7.1" 4]
def art7_1_lid4_vanRechtswege (deedHetAlRechtmatig naarAardEnOmvangGelijk : Bool) (vergunningplichtSinds op : Datum) : Bool :=
  deedHetAlRechtmatig && naarAardEnOmvangGelijk && vergunningplichtSinds == art7_4_inwerkingtreding &&
    decide (art7_4_inwerkingtreding.nr ≤ op.nr ∧ op.nr < (⟨2026, 1, 2⟩ : Datum).nr)

/-- **Bevinding: voor de strengere regels van augustus 2026 is er letterlijk geen overgangsrecht.** Wie al jaren elektrisch vaart, krijgt geen twee jaar de
tijd: het overgangsrecht kijkt naar de inwerkingtreding van de verordening zelf, op 2 januari 2024, en is op 2 januari 2026 uitgewerkt. -/
theorem art7_1_lid4_elektrischeSloep (op : Datum) : art7_1_lid4_vanRechtswege true true ⟨2026, 8, 10⟩ op = false := by
  have : ((⟨2026, 8, 10⟩ : Datum) == art7_4_inwerkingtreding) = false := by decide
  simp [art7_1_lid4_vanRechtswege, this]

/-- Voor een plicht uit 2024 liep de vergunning van rechtswege tot en met 1 januari 2026. -/
theorem art7_1_lid4_tweeJaar :
    art7_1_lid4_vanRechtswege true true ⟨2024, 1, 2⟩ ⟨2026, 1, 1⟩ = true ∧ art7_1_lid4_vanRechtswege true true ⟨2024, 1, 2⟩ ⟨2026, 1, 2⟩ = false := by
  decide +kernel

end Wetgeving.WaterschapsverordeningHollandseDelta
