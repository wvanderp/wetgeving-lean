import Basis.Verwijzing
import Basis.Looptijd

/-!
# Aanwijzingsbesluit gebieden verboden drankgebruik Nissewaard 2022 (CVDR680095)

Besluit van het college van 12 juli 2022 op grond van APV 2:48 lid 1.
Bron: Gemeenteblad 2022, 340753 (26 juli 2022).
-/

namespace Wetgeving.DrankgebruikNissewaard

/-- De gebieden van art. 1, met de grenzen uit het besluit. -/
inductive Gebied where
  /-- 1: Akkersweg, Akkersdonk, Lenteakker, fietspad Lenteakker-Zuidakker en Zuidakker. -/
  | akkersCentrum
  /-- 2: Neptunusstraat, Planetenlaan, Poolsterstraat en de watergang langs Duikerhoek. -/
  | winkelcentrumSterrenhof
  /-- 3: Symfonielaan, Fagotstraat en Saxofoonstraat. -/
  | symfonieplein
  /-- 4: Meeldijk, fietspad Meeldijk-Pommerolgaard, Pommerolgaard, Kreek en Hekelingsweg. -/
  | parkBraband
  /-- 5: Westdijk, Parelgras en Liesgras. -/
  | westdijk
  /-- 6: Heemraadlaan, Hekelingseweg, Wijkbeher en Aspergedreef. -/
  | metrostationHeemraadlaan
  /-- 7: Joke Smitlaan, Annie Romein-Verschoorlaan, Nieuwe Putse Korteweg, Mildenburgallee,
  Gossinklaan, fietspad Gossinklaan-Drogendijk en Drogendijk. -/
  | winkelcentrumMaaswijk
  /-- 8: De Dijkgraaf, De Schouw en De Landmeter. -/
  | waterland
  /-- 9: Amerstraat, fietspad Amerstraat-De Zoom, De Zoom, Donaulaan, Rivierlaan, Zaanstraat,
  Donaulaan en Eemstraat. -/
  | schenkel
  /-- 10: de grenzen van het groengebied op de tekening. -/
  | parkWaterland
  /-- 11: Dorpstraat, Tuinpad, Lede en Schoollaan (Hekelingen). -/
  | dorpspleinHekelingen
  /-- 12: Schenkelweg, Ruwaard van Puttenweg, Hekelingsweg en Groene Kruisweg. -/
  | spijkenisseCentrum
  /-- 13: Anjerstraat, Hoogwerfsingel, Winston Churchilllaan en Willemshoevelaan. -/
  | winkelcentrumPlateau
  /-- 14: Vondelsingel, A.M. de Jongstraat, Tollensstraat en Multatulistraat. -/
  | winkelsVondelsingel
  /-- 15: Hoeklaan, Vereijleweg, Ganzenhoek, Zwanenhoek en Gruttohoek. -/
  | winkelsZwanenhoek
  /-- 16: Willemstraat, Kerkstraat, Jhr. Mr. A.F. de Savornin Lohmanstraat, Mr. P.J. Oudweg,
  Mr. G. Groen van Prinstererlaan, Raadhuisstraat en Nijverheidstraat (Zuidland). -/
  | winkelcentrumLandshof
  /-- 17: parkeerterrein aan de Gemeenlandsedijk (Noord Abbenbroek). -/
  | parkeerterreinAbbenbroekNoord
  /-- 18: parkeerterrein aan de Gemeenlandsedijk ter hoogte van de molen (Zuid Abbenbroek). -/
  | parkeerterreinAbbenbroekZuid
  /-- 19: parkeerterrein aan het Prinses Julianaplein en de Roosendaalweg (Geervliet). -/
  | parkeerterreinDeHaveling
  /-- 20: parkeerterrein aan de Toldam (Heenvliet). -/
  | parkeerterreinToldam
  /-- 21: elke voor het publiek toegankelijke en als zodanig ingerichte speelplaats met
  speeltoestellen, waar ook in de gemeente. -/
  | speelplaatsMetToestellen
  deriving DecidableEq, Repr

/-- Art. 3: in werking op de dag na de bekendmaking van 26 juli 2022. Art. 2 trekt alle eerdere
aanwijzingen in. -/
@[artikel "3"]
def art3_looptijd : Looptijd := ⟨⟨2022, 7, 27⟩, none⟩

/-- Koppelpunt voor APV 2:48 lid 1: een plek in gebied `g` (`none`: in geen van de gebieden) is op
datum `op` aangewezen. -/
@[artikel "1"]
def art1_aangewezen (g : Option Gebied) (op : Datum) : Bool :=
  g.isSome && art3_looptijd.geldtOp op

/-- Op de peildatum zijn alle gebieden aangewezen, en daarbuiten geen enkele plek. -/
theorem art1_peildatum (g : Option Gebied) : art1_aangewezen g peildatum = g.isSome := by
  have : art3_looptijd.geldtOp peildatum = true := by decide
  simp [art1_aangewezen, this]

/-- Op de dag van bekendmaking gold het besluit nog niet. -/
example : art1_aangewezen (some .westdijk) ⟨2022, 7, 26⟩ = false ∧
    art1_aangewezen (some .westdijk) ⟨2022, 7, 27⟩ = true := by decide

end Wetgeving.DrankgebruikNissewaard
