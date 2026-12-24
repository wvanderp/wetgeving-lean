import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H01.Bestuursorgaan

/-!
# Awb, art. 1:6–1:9: waar de wet niet geldt, en de uitvoering van bindende EU-besluiten

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>
-/

namespace Wetgeving.Awb

/-- Art. 1:6: waarop de hoofdstukken 2 tot en met 8 en 10 niet van toepassing zijn. -/
@[artikel "1:6"]
inductive Art1_6_Uitzondering where
  /-- a: opsporing en vervolging van strafbare feiten en tenuitvoerlegging van strafrechtelijke beslissingen. Een
  strafbeschikking is dus geen Awb-beschikking met bezwaar en beroep. -/
  | strafrecht
  /-- b: tenuitvoerlegging van vrijheidsbenemende maatregelen op grond van de Vreemdelingenwet 2000. -/
  | vrijheidsbenemingVreemdelingenwet
  /-- c: tenuitvoerlegging van andere vrijheidsbenemende maatregelen in een inrichting die in hoofdzaak bestemd is voor
  de tenuitvoerlegging van strafrechtelijke beslissingen. -/
  | vrijheidsbenemingInStrafinrichting
  /-- d: uitvoering van de Wet militair tuchtrecht. -/
  | militairTuchtrecht
  /-- e: uitvoering van de Wet toetsing levensbeëindiging op verzoek en hulp bij zelfdoding. -/
  | levensbeeindiging
  deriving DecidableEq, Repr

/-- Art. 1:6: is dit hoofdstuk van de Awb van toepassing op een handeling die wel of niet onder een uitzondering
valt? Het artikel sluit alleen hoofdstukken uit; of een hoofdstuk verder geldt, bepaalt dat hoofdstuk zelf. -/
@[artikel "1:6"]
def art1_6_nietUitgesloten (u : Option Art1_6_Uitzondering) (hoofdstuk : Nat) : Bool :=
  u.isNone || !((2 ≤ hoofdstuk && hoofdstuk ≤ 8) || hoofdstuk == 10)

vereist Vreemdelingenwet2000 voor Art1_6_Uitzondering omdat "onder b: vrijheidsbenemende maatregelen"
vereist WetMilitairTuchtrecht voor Art1_6_Uitzondering omdat "onder d: besluiten en handelingen ter uitvoering"
vereist WetToetsingLevensbeeindiging voor Art1_6_Uitzondering omdat "onder e: besluiten en handelingen ter uitvoering"

/-- Hoofdstuk 9 (klachten) wordt nooit uitgesloten. Over het optreden van de politie bij de opsporing kan dus worden
geklaagd volgens de Awb, terwijl bezwaar (hoofdstuk 7) niet kan. -/
theorem art1_6_klachtrechtBlijft (u : Option Art1_6_Uitzondering) :
    art1_6_nietUitgesloten u 9 = true ∧ art1_6_nietUitgesloten (some .strafrecht) 7 = false := by
  rcases u with _ | u
  · decide
  · cases u <;> decide

/-! ## Titel 1.2: uitvoering van bindende besluiten van organen van de Europese Unie -/

/-- Van wie het bindende besluit komt dat wordt uitgevoerd (art. 1:7 lid 1 en 1:8 lid 1). -/
@[artikel "1:7" 1, artikel "1:8" 1]
inductive Art1_7_EuOrgaan where
  | raad
  /-- Het Europees Parlement en de Raad gezamenlijk. -/
  | parlementEnRaad
  | commissie
  /-- Een ander orgaan of een andere instelling, zoals de Europese Centrale Bank. -/
  | ander
  deriving DecidableEq, Repr

/-- Wat er wordt voorbereid. -/
@[artikel "1:9"]
inductive Art1_9_Voornemen where
  | besluit
  | wetsvoorstel
  deriving DecidableEq, Repr

/-- Een voorgenomen besluit of wetsvoorstel. -/
@[artikel "1:7" 1, artikel "1:8" 1]
structure EuUitvoering where
  voornemen : Art1_9_Voornemen
  /-- Het komt van een bestuursorgaan (art. 1:1). -/
  doorBestuursorgaan : Bool
  euOrgaan : Art1_7_EuOrgaan
  euBesluitBindend : Bool
  /-- Het strekt uitsluitend tot uitvoering van dat EU-besluit; eigen nationale keuzes horen er niet in. -/
  uitsluitendUitvoering : Bool
  deriving DecidableEq, Repr

/-- Art. 1:9: titel 1.2 geldt voor besluiten van bestuursorganen en, van overeenkomstige toepassing, voor voorstellen
van wet. -/
@[artikel "1:9"]
def art1_9_titelGeldt (u : EuUitvoering) : Bool :=
  match u.voornemen with
  | .besluit => u.doorBestuursorgaan
  | .wetsvoorstel => true

/-- De gemeenschappelijke voorwaarde van art. 1:7 lid 1 en 1:8 lid 1: het voornemen strekt uitsluitend tot uitvoering van
een bindend besluit van de Raad, van Parlement en Raad gezamenlijk of van de Commissie. -/
@[artikel "1:7" 1, artikel "1:8" 1, artikel "1:9"]
def EuUitvoering.vrijgesteld (u : EuUitvoering) : Bool :=
  art1_9_titelGeldt u && u.uitsluitendUitvoering && u.euBesluitBindend && u.euOrgaan != .ander

/-- Een wettelijk voorgeschreven raadpleging voordat een besluit kan worden genomen (art. 1:7). -/
@[artikel "1:7"]
inductive Art1_7_Raadpleging where
  | advies
  | externOverleg
  /-- Lid 2: het horen van de Raad van State. -/
  | raadVanState
  deriving DecidableEq, Repr

/-- Art. 1:7: blijft het voorschrift gelden dat eerst advies moet worden gevraagd of extern overleg gevoerd? -/
@[artikel "1:7" 1, artikel "1:7" 2]
def art1_7_voorschriftGeldt (r : Art1_7_Raadpleging) (u : EuUitvoering) : Bool :=
  r == .raadVanState || !u.vrijgesteld

/-- Een wettelijk voorgeschreven kennisgeving van een ontwerpbesluit (art. 1:8). -/
@[artikel "1:8"]
inductive Art1_8_Kennisgeving where
  /-- Overlegging van het ontwerp van een algemene maatregel van bestuur of ministeriële regeling aan de
  Staten-Generaal. Lid 2 onder a: volgens de wet kan een Kamer, of een aantal leden, wensen dat het onderwerp of de
  inwerkingtreding bij wet wordt geregeld. Lid 2 onder b: art. 21.6 lid 4 Wet milieubeheer is van toepassing. -/
  | overleggingStatenGeneraal (kanRegelingBijWetWensen art21_6_lid4Wm : Bool)
  | andere
  deriving DecidableEq, Repr

/-- Art. 1:8 lid 2: de overlegging waarop lid 1 niet van toepassing is. -/
@[artikel "1:8" 2]
def art1_8_lid2_uitgezonderd : Art1_8_Kennisgeving → Bool
  | .overleggingStatenGeneraal wens wm => wens || wm
  | .andere => false

/-- Art. 1:8: blijft het voorschrift gelden dat van het ontwerp kennis moet worden gegeven? -/
@[artikel "1:8" 1, artikel "1:8" 2]
def art1_8_voorschriftGeldt (k : Art1_8_Kennisgeving) (u : EuUitvoering) : Bool :=
  art1_8_lid2_uitgezonderd k || !u.vrijgesteld

vereist Grondwet art "73" lid 1 voor Art1_7_Raadpleging omdat "lid 2: het horen van de Raad van State"
vereist WetMilieubeheer art "21.6" lid 4 voor Art1_8_Kennisgeving omdat "lid 2 onder b"

/-- Zodra een voornemen meer doet dan uitvoeren, gelden alle voorschriften over advies en kennisgeving gewoon. -/
theorem art1_7_1_8_nationaleKeuze (u : EuUitvoering) (h : u.uitsluitendUitvoering = false)
    (r : Art1_7_Raadpleging) (k : Art1_8_Kennisgeving) :
    art1_7_voorschriftGeldt r u = true ∧ art1_8_voorschriftGeldt k u = true := by
  simp [art1_7_voorschriftGeldt, art1_8_voorschriftGeldt, EuUitvoering.vrijgesteld, h]

/-- Waarom art. 1:9 nodig is: de wetgevende macht is geen bestuursorgaan (art. 1:1 lid 2 onder a). -/
example : art1_1_bestuursorgaan true true (.staatsorgaan .wetgevendeMacht) = false ∧
    (EuUitvoering.mk .wetsvoorstel false .parlementEnRaad true true).vrijgesteld = true := by decide

end Wetgeving.Awb
