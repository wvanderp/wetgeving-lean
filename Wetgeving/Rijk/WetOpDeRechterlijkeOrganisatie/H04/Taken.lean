import Basis.Kalender
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Kamers
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H01.Stemming

/-!
# Wet op de rechterlijke organisatie, hoofdstuk 4, afdeling 1 (art. 124–129): taken en bevoegdheden van het openbaar ministerie

Bron: BWBR0001830, toestand 2023-07-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0001830/2024-02-09>
-/

namespace Wetgeving.WetOpDeRechterlijkeOrganisatie

/-- Art. 124: strafrechtelijke handhaving, en andere taken die een wet het openbaar ministerie geeft. -/
@[artikel "124"]
def art124_taak (strafrechtelijkeHandhaving bijWetVastgesteld : Bool) : Bool := strafrechtelijkeHandhaving || bijWetVastgesteld

/-- Art. 125: wie is het openbaar ministerie? Het College van procureurs-generaal en de ambten van onderdeel 6° en 7°. Een procureur-generaal is dat als
lid van het College. -/
@[artikel "125"]
def oefentOMTakenUit : Functionaris → Bool
  | .rechterlijk a => a.onderdeel == 5 || a.onderdeel == 6 || a.onderdeel == 7
  | .procureurGeneraalNietRechterlijk => true
  | _ => false

/-- Officieren in opleiding en andere parketambtenaren horen er niet bij; zij werken alleen met een opdracht (art. 126). -/
example : oefentOMTakenUit (.rechterlijk .officierInOpleiding) = false ∧ oefentOMTakenUit .parketambtenaar = false ∧
    oefentOMTakenUit (.rechterlijk .procureurGeneraalHR) = false := by decide

/-! ## Wie "de officier van justitie" is (art. 125a) -/

/-- Aan wie een wet een bevoegdheid geeft. -/
@[artikel "125a" 1, artikel "125a" 2]
inductive Bevoegdheidsdrager where
  | officierVanJustitie | advocaatGeneraal
  deriving DecidableEq, Repr

/-- Art. 125a: elk ambt van onderdeel 7° kan een bevoegdheid van "de officier van justitie" uitoefenen, elk ambt van 6° een van "de advocaat-generaal",
tenzij de regeling of de aard van de bevoegdheid zich verzet. -/
@[artikel "125a" 1, artikel "125a" 2]
def Bevoegdheidsdrager.kan (b : Bevoegdheidsdrager) (a : Ambt) (verzetZich : Bool) : Bool :=
  !verzetZich && match b with
    | .officierVanJustitie => a.onderdeel == 7
    | .advocaatGeneraal => a.onderdeel == 6

/-- **Een officier is geen advocaat-generaal**: geen enkel ambt heeft beide soorten bevoegdheden. -/
theorem officier_geenAG (a : Ambt) (v w : Bool) :
    ¬ (Bevoegdheidsdrager.kan .officierVanJustitie a v = true ∧ Bevoegdheidsdrager.kan .advocaatGeneraal a w = true) := by
  cases a <;> simp [Bevoegdheidsdrager.kan, Ambt.onderdeel]

/-- Officieren die alleen enkelvoudige zittingen doen (art. 136 lid 6, 137 lid 6, 137a lid 5 en 137b lid 6). -/
@[artikel "136" 6, artikel "137" 6, artikel "137a" 5, artikel "137b" 6]
def Ambt.alleenEnkelvoudig (a : Ambt) : Bool := a == .officierEnkelvoudigeZittingen || a == .plvOfficierEnkelvoudigeZittingen

/-- **Wie mag bij welke kamer van de rechtbank optreden?** Een officier enkelvoudige zittingen heeft alle bevoegdheden van een officier, behalve het optreden
bij een meervoudige kamer. -/
@[artikel "136" 6, artikel "137" 6, artikel "137a" 5, artikel "137b" 6, artikel "125a" 1]
def magOptreden (a : Ambt) (k : Kamer) : Bool :=
  k.gerecht == .rechtbank && a.onderdeel == 7 && !(a.alleenEnkelvoudig && decide (1 < k.samenstelling.totaal))

/-- Zo kan hij bij de politierechter en de kinderrechter staan, en niet bij de meervoudige militaire kamer. -/
example : magOptreden .officierEnkelvoudigeZittingen .politierechter = true ∧ magOptreden .officierEnkelvoudigeZittingen .kinder = true ∧
    magOptreden .officierEnkelvoudigeZittingen (.militair true) = false ∧ magOptreden .officier (.militair true) = true := by decide

/-! ## Opdracht aan een andere ambtenaar (art. 126) -/

/-- Wie zijn bevoegdheid kan opdragen (art. 126 lid 1). -/
@[artikel "126" 1]
def Ambt.kanOpdragen : Ambt → Bool
  | .hoofdofficier | .plvHoofdofficier | .seniorOfficierA | .seniorOfficier | .officier | .substituutOfficier
  | .officierEnkelvoudigeZittingen | .landelijkHoofdadvocaatGeneraal | .hoofdadvocaatGeneraal | .seniorAdvocaatGeneraal
  | .advocaatGeneraal => true
  | _ => false

/-- **Drie plaatsvervangers kunnen niets opdragen**: zij staan wel in onderdeel 6° en 7° van art. 1, maar niet in de lijst van art. 126. -/
theorem opdragen_nietDoorPlaatsvervangers (a : Ambt) (h : a.onderdeel = 6 ∨ a.onderdeel = 7) :
    a.kanOpdragen = false ↔ a = .plvAdvocaatGeneraal ∨ a = .plvOfficier ∨ a = .plvOfficierEnkelvoudigeZittingen := by
  cases a <;> simp_all [Ambt.kanOpdragen, Ambt.onderdeel]

/-- Een opdracht aan een andere bij het parket werkzame ambtenaar. -/
@[artikel "126" 1, artikel "126" 3]
structure Opdracht where
  door : Ambt
  /-- Lid 1: het hoofd van het parket heeft ingestemd. -/
  instemmingHoofd : Bool
  /-- Lid 3: de regeling of de aard van de bevoegdheid verzet zich ertegen. -/
  verzetZich : Bool := false
  /-- Lid 3: optreden op de terechtzitting in strafzaken. -/
  terechtzittingStrafzaak : Bool := false
  /-- Lid 3: een dwangmiddel uit titel IV van Boek 1 van het Wetboek van Strafvordering, zoals aanhouding buiten heterdaad of inbeslagneming. -/
  dwangmiddel : Bool := false
  deriving DecidableEq, Repr

/-- Art. 126 lid 1 en 3: is de opdracht toegestaan? -/
@[artikel "126" 1, artikel "126" 3]
def Opdracht.toegestaan (o : Opdracht) : Bool :=
  o.door.kanOpdragen && o.instemmingHoofd && !o.verzetZich && !o.terechtzittingStrafzaak && !o.dwangmiddel

/-- **Alleen een officier of advocaat-generaal zelf staat in een strafzaak voor de rechter**, wat het parket ook afspreekt. -/
theorem terechtzitting_nietOpdragen (o : Opdracht) (h : o.terechtzittingStrafzaak = true) : o.toegestaan = false := by simp [Opdracht.toegestaan, h]

/-- Art. 126 lid 2 en 133 lid 2: de uitoefening is in naam en onder verantwoordelijkheid van wie de opdracht of machtiging gaf. -/
@[artikel "126" 2, artikel "133" 2]
def verantwoordelijke {P : Type} (opdrachtgever : P) (_uitvoerder : P) : P := opdrachtgever

/-! ## De aanwijzing van de minister (art. 127–129) -/

/-- Art. 127: algemeen of bijzonder, over elke taak van het openbaar ministerie. -/
@[artikel "127"]
inductive MinisterAanwijzing where
  | algemeen
  /-- In een concreet geval; dan geldt art. 128. -/
  | concreet
  deriving DecidableEq, Repr

/-- De gang van een aanwijzing in een concreet geval (art. 128). -/
@[artikel "128" 1, artikel "128" 2, artikel "128" 3, artikel "128" 4]
structure Aanwijzingsgang where
  /-- Lid 1 en 2: voornemen en motivering zijn aan het College meegedeeld, dat zijn zienswijze kon geven. -/
  voornemenGemeld : Bool
  collegeKonReageren : Bool
  gemotiveerd : Bool
  schriftelijk : Bool
  /-- Lid 4: schriftelijk kon niet, vanwege de vereiste spoed. -/
  spoed : Bool := false
  gegeven : Dag
  /-- Lid 4: de dag waarop een mondelinge aanwijzing op schrift is gesteld. -/
  opSchrift : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 128 lid 1–4: is de aanwijzing volgens de regels gegeven? Mondeling kan alleen bij spoed, met een schriftelijke versie binnen een week. -/
@[artikel "128" 1, artikel "128" 2, artikel "128" 3, artikel "128" 4]
def Aanwijzingsgang.inOrde (a : Aanwijzingsgang) : Bool :=
  a.voornemenGemeld && a.collegeKonReageren && a.gemotiveerd &&
    (a.schriftelijk || (a.spoed && a.opSchrift.any fun d => decide (a.gegeven ≤ d) && decide (d ≤ a.gegeven + weken 1)))

/-- Wat een concrete aanwijzing inhoudt. -/
@[artikel "128" 5, artikel "128" 6]
structure ConcreteAanwijzing where
  /-- Lid 6: niet of niet verder opsporen of vervolgen. -/
  nietVervolgen : Bool
  /-- Het belang van de staat verzet zich tegen openbaarheid van de stukken, naar het oordeel van de minister. -/
  staatsbelang : Bool
  deriving DecidableEq, Repr

/-- Wat er in het strafdossier komt (art. 128 lid 5). -/
@[artikel "128" 5]
inductive Dossierstuk where
  /-- De aanwijzing, het voornemen en de zienswijze. -/
  | alleStukken
  /-- Alleen een verklaring dat er een aanwijzing is gegeven. -/
  | verklaring
  deriving DecidableEq, Repr

/-- Art. 128 lid 5. -/
@[artikel "128" 5]
def ConcreteAanwijzing.inDossier (a : ConcreteAanwijzing) : Dossierstuk := if a.staatsbelang then .verklaring else .alleStukken

/-- Art. 128 lid 6: worden de Kamers ingelicht, en met stukken? Het staatsbelang beperkt de stukken. Gelezen is dat de melding zelf blijft; de andere lezing laat
met de stukken ook de melding vervallen. -/
@[artikel "128" 6]
def ConcreteAanwijzing.kamersIngelicht (a : ConcreteAanwijzing) : Bool × Bool := (a.nietVervolgen, a.nietVervolgen && !a.staatsbelang)

/-- **Een geheime aanwijzing bestaat niet.** De rechter en de verdachte zien altijd dat er een is gegeven, ook bij een staatsbelang. Van een aanwijzing om wél te
vervolgen hoort de Kamer niets. -/
theorem aanwijzing_altijdZichtbaar (a : ConcreteAanwijzing) :
    (a.inDossier = .alleStukken ∨ a.inDossier = .verklaring) ∧ (a.kamersIngelicht.1 = true ↔ a.nietVervolgen = true) := by
  refine ⟨?_, Iff.rfl⟩
  unfold ConcreteAanwijzing.inDossier
  cases a.staatsbelang <;> simp

/-- Volgt de aanwijzing, ook als de zienswijze van het College negatief is? -/
@[artikel "128" 1, artikel "128" 2]
def aanwijzingGeldtTochNaZienswijze (_collegeTegen : Bool) (a : Aanwijzingsgang) : Bool := a.inOrde

/-- **Het College kan de minister niet tegenhouden, de Raad voor de rechtspraak wel** (art. 93 lid 4, `raad_blokkeert`). -/
theorem college_blokkeertNiet (a : Aanwijzingsgang) : aanwijzingGeldtTochNaZienswijze true a = aanwijzingGeldtTochNaZienswijze false a := rfl

/-- Art. 129: leden van het openbaar ministerie informeren het College, het College de minister. -/
@[artikel "129" 1, artikel "129" 2]
inductive InformatieplichtOM where
  | collegeAanMinister | ledenAanCollege
  deriving DecidableEq, Repr

/-- Aan wie de informatie doorgaat. -/
@[artikel "129" 1, artikel "129" 2]
def InformatieplichtOM.geldt (_ : InformatieplichtOM) (nodig : Bool) : Bool := nodig

end Wetgeving.WetOpDeRechterlijkeOrganisatie
