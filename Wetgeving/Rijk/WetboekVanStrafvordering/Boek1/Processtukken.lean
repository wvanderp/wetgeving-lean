import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Vervolging

/-!
# Wetboek van Strafvordering, Boek 1, titel IIA: kennisneming van processtukken (art. 30–34)

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Het soort processtuk, voor de vraag wat niet mag worden onthouden (art. 31). -/
@[artikel "31"]
inductive Processtuk where
  /-- a: proces-verbaal van zijn eigen verhoor. -/
  | eigenVerhoor
  /-- b: verhoor of handeling waar hij of zijn raadsman bij mocht zijn; `bevel46`: tijdelijk onkundig houden, met een bevel van
  art. 46 lid 1. -/
  | mochtBijZijn (bevel46 : Bool)
  /-- c: verhoor waarvan de volledige inhoud hem mondeling is meegedeeld. -/
  | inhoudMeegedeeld
  | overig
  deriving DecidableEq, Repr

/-- Hoever de zaak is, voor art. 30, 33 en 149b. -/
structure Inzagefase where
  /-- Art. 30 lid 1: het eerste verhoor na aanhouding heeft plaatsgehad. -/
  eersteVerhoorNaAanhouding : Bool := false
  /-- Art. 33: de dagvaarding in eerste aanleg is betekend of een strafbeschikking is uitgevaardigd. -/
  dagvaardingOfStrafbeschikking : Bool := false
  deriving DecidableEq, Repr

/-- Art. 31: stukken die nooit mogen worden onthouden. -/
@[artikel "31"]
def Processtuk.altijd : Processtuk → Bool
  | .eigenVerhoor | .inhoudMeegedeeld => true
  | .mochtBijZijn bevel => !bevel
  | .overig => false

/-- Art. 30 lid 3, 31 en 33: mag de officier dit stuk onthouden? Alleen als het onderzoek dat vordert, het stuk niet onder art. 31
valt, en er nog niet is gedagvaard. Daarna kan het alleen nog via art. 149b (`machtiging149b`). -/
@[artikel "30" 3, artikel "31", artikel "33"]
def Processtuk.magOnthouden (s : Processtuk) (f : Inzagefase) (onderzoekVordert machtiging149b : Bool) : Bool :=
  if f.dagvaardingOfStrafbeschikking then machtiging149b else onderzoekVordert && !s.altijd

/-- Na de dagvaarding is het belang van het onderzoek geen reden meer om stukken achter te houden. -/
theorem art33_naDagvaarding (s : Processtuk) (f : Inzagefase) (h : f.dagvaardingOfStrafbeschikking = true) (o : Bool) :
    s.magOnthouden f o false = false := by simp [Processtuk.magOnthouden, h]

/-- Art. 30 lid 1: heeft de verdachte op verzoek recht op kennisneming? In elk geval vanaf het eerste verhoor na aanhouding;
daarvóór beslist de officier. -/
@[artikel "30" 1]
def art30_lid1_inElkGeval (verzoek : Bool) (f : Inzagefase) : Bool :=
  verzoek && (f.eersteVerhoorNaAanhouding || f.dagvaardingOfStrafbeschikking)

/-- Een weigering waartegen bij de rechter-commissaris bezwaar openstaat. -/
inductive Stukkenweigering where
  /-- Art. 30 lid 4: stukken onthouden. -/ | kennisneming
  /-- Art. 32 lid 4: geen afschrift. -/ | afschrift
  /-- Art. 32a lid 3: geen vertaling. -/ | vertaling
  deriving DecidableEq, Repr

/-- Art. 30 lid 4, 32 lid 4 en 32a lid 3: veertien dagen na dagtekening van de mededeling. -/
@[artikel "30" 4, artikel "32" 4, artikel "32a" 3]
def bezwaarStukken_laatsteDag (mededeling : Dag) : Dag := uitersteDag mededeling 14

/-- Art. 30 lid 4: is het bezwaarschrift op tijd? Tegen het onthouden van stukken kan de verdachte "daarna telkens na periodes
van dertig dagen" opnieuw bezwaar maken. Het model leest: weer op de dertigste, zestigste … dag na afloop van de eerste termijn
of later, dus ten minste dertig dagen na het vorige bezwaar (`vorige`). Tegen de andere weigeringen kan het één keer. -/
@[artikel "30" 4, artikel "32" 4, artikel "32a" 3]
def Stukkenweigering.bezwaarTijdig (w : Stukkenweigering) (mededeling ingediend : Dag) (vorige : Option Dag := none) : Bool :=
  decide (ingediend ≤ bezwaarStukken_laatsteDag mededeling) ||
    (w == .kennisneming && match vorige with
      | some v => decide (v + 30 ≤ ingediend)
      | none => decide (bezwaarStukken_laatsteDag mededeling + 30 ≤ ingediend))

/-- **Wie de termijn voor afschrift of vertaling mist, is te laat; bij onthouden stukken komt er telkens een nieuwe kans.** -/
theorem bezwaarStukken_herhaling (m : Dag) :
    Stukkenweigering.kennisneming.bezwaarTijdig m (bezwaarStukken_laatsteDag m + 30) = true ∧
    Stukkenweigering.afschrift.bezwaarTijdig m (bezwaarStukken_laatsteDag m + 30) = false := by
  constructor <;> simp [Stukkenweigering.bezwaarTijdig]

/-- Bij wie de rechter-commissaris vóór zijn beslissing te rade gaat. -/
inductive TeHoren where
  | officier | verdachteHoren | verdachteOpmerkingen
  deriving DecidableEq, Repr

/-- Art. 30 lid 4, 32 lid 4 en 32a lid 3: wie moet worden gehoord. Bij een geweigerd afschrift alleen de officier. -/
@[artikel "30" 4, artikel "32" 4, artikel "32a" 3]
def Stukkenweigering.horen : Stukkenweigering → List TeHoren
  | .kennisneming => [.officier, .verdachteOpmerkingen]
  | .afschrift => [.officier]
  | .vertaling => [.officier, .verdachteHoren]

/-- Bij het bezwaar over een afschrift hoeft de verdachte zelf niet aan het woord te komen. -/
theorem art32_verdachteNietGehoord : Stukkenweigering.afschrift.horen = [.officier] := rfl

/-- Art. 30 lid 2 en 34 lid 3: de rechter-commissaris kan een officier die in gebreke blijft een termijn stellen, op verzoek van de
verdachte en na de officier te horen. -/
@[artikel "30" 2, artikel "34" 3]
def termijnStellen (inGebreke verzoekVerdachte officierGehoord : Bool) : Bool := inGebreke && verzoekVerdachte && officierGehoord

/-- Art. 32 lid 1–3 en 5: krijgt de verdachte afschrift van een stuk dat hij mag inzien? Niet als een belang van lid 2 zich verzet
(dan krijgt hij schriftelijk bericht) en niet als het onderzoek erdoor wordt opgehouden. -/
@[artikel "32" 1, artikel "32" 2, artikel "32" 3, artikel "32" 5]
def art32_afschrift (magInzien houdtOnderzoekOp : Bool) (beperking : Option Beperkingsbelang) : Bool :=
  magInzien && !houdtOnderzoekOp && beperking.isNone

/-- Een verzoek om vertaling van processtukken (art. 32a). -/
@[artikel "32a"]
structure Vertaalverzoek where
  beheerstNederlandsOnvoldoende : Bool
  kennisnemingToegestaan : Bool
  noodzakelijkVoorVerdediging : Bool
  schriftelijk : Bool
  omschreven : Bool
  gemotiveerd : Bool
  deriving DecidableEq, Repr

/-- Art. 32a lid 1: voldoet het verzoek? -/
@[artikel "32a" 1]
def Vertaalverzoek.voldoet (v : Vertaalverzoek) : Bool :=
  v.beheerstNederlandsOnvoldoende && v.kennisnemingToegestaan && v.noodzakelijkVoorVerdediging && v.schriftelijk &&
    v.omschreven && v.gemotiveerd

/-- Art. 32a lid 2: aan wie het verzoek is gericht: aan de officier (`true`) of aan het gerecht. -/
@[artikel "32a" 2]
def art32a_aanOfficier (voorbereidendOnderzoek : Bool) : Bool := voorbereidendOnderzoek

/-- Een verzoek om stukken te voegen of eerst in te zien (art. 34). -/
@[artikel "34"]
structure Voegingsverzoek where
  specifiekOmschreven : Bool
  schriftelijk : Bool
  gemotiveerd : Bool
  /-- Lid 4: de officier vindt dat het geen processtukken zijn, of voeging onverenigbaar met een belang van art. 187d lid 1. -/
  weigeringsgrond : Bool := false
  machtigingRechterCommissaris : Bool := false
  deriving DecidableEq, Repr

/-- Art. 34 lid 1 en 2: voldoet het verzoek aan de vorm? -/
@[artikel "34" 1, artikel "34" 2]
def Voegingsverzoek.voldoet (v : Voegingsverzoek) : Bool := v.specifiekOmschreven && v.schriftelijk && v.gemotiveerd

/-- Art. 34 lid 4: mag de officier weigeren? Alleen op een van de twee gronden en met een schriftelijke machtiging van de
rechter-commissaris. -/
@[artikel "34" 4]
def Voegingsverzoek.magWeigeren (v : Voegingsverzoek) : Bool := v.weigeringsgrond && v.machtigingRechterCommissaris

/-- **De officier kan een verzoek om voeging niet zelf afwijzen.** Een processtuk onthouden (art. 30 lid 3) kan hij wel alleen. -/
theorem art34_nietAlleen (v : Voegingsverzoek) (h : v.machtigingRechterCommissaris = false) :
    v.magWeigeren = false ∧ Processtuk.overig.magOnthouden {} true false = true := by
  simp [Voegingsverzoek.magWeigeren, h, Processtuk.magOnthouden, Processtuk.altijd]

end Wetgeving.WetboekVanStrafvordering
