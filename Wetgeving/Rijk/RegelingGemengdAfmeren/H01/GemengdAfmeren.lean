import Basis.Verwijzing
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H03.Tekens
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H05.Verkeerstekens

/-!
# Regeling gemengd afmeren

Bron: BWBR0051061, toestand 1 juli 2025. <https://wetten.overheid.nl/BWBR0051061/2025-07-01>

Schepen met gevaarlijke stoffen houden op een ligplaats of bij een sluis afstand (art. 6.28 en 7.07 Binnenvaartpolitiereglement, BPR). Op aangewezen
plaatsen hoeft dat niet voor de schepen van art. 2 lid 1. Hoe dat doorwerkt, staat in `Samenhang/Binnenvaartpolitiereglement.lean`.
-/

namespace Wetgeving.RegelingGemengdAfmeren

open Binnenvaartpolitiereglement (GevaarlijkeStof art3_14_lid6_aantal teken?)

/-- Een schip, voor art. 2 lid 1. -/
@[artikel "2" 1]
structure Schip where
  /-- Aanhef: een binnenschip of zeeschip met een certificaat van onderzoek (art. 9 lid 1 Binnenvaartwet). -/
  certificaatVanOnderzoek : Bool := true
  /-- De gevaarlijke stoffen van art. 3.14 BPR aan boord. -/
  stoffen : List GevaarlijkeStof := []
  /-- Onder a: een zeegaand schip met de tekens van art. 10.04 lid 1 BPR. -/
  zeegaandMetTekens : Bool := false
  /-- Onder c: droge bulk met de eis VE03 (ADN 7.1.6.12). -/
  drogeBulkVe03 : Bool := false
  /-- Onder d: vaste bulklading die met ontsmettingsmiddelen is behandeld. -/
  ontsmetteBulk : Bool := false
  /-- Onder e: een duwbak zonder eigen motor die niet aan een duwboot is gekoppeld. -/
  losseDuwbak : Bool := false
  /-- Onder f: een passagiersschip, of een ander vaartuig met een of meer passagiers. -/
  passagiers : Bool := false
  /-- Onder g: een pleziervaartuig. -/
  pleziervaartuig : Bool := false
  /-- Onder h: een enkelwandig tankschip. -/
  enkelwandigTankschip : Bool := false
  /-- Onder i: de lading is aangemeld in het Informatie- en Volgsysteem voor de Scheepvaart. -/
  aangemeld : Bool := true
  /-- Onder i, uitzondering: een bunkerschip met lading met een vlampunt van 55 °C of hoger. -/
  bunkerschipVlampunt55 : Bool := false
  /-- Onder j en k: het aantal tankcontainers met brandbare stoffen en met schadelijke stoffen. -/
  tankcontainersBrandbaar : Nat := 0
  tankcontainersSchadelijk : Nat := 0
  deriving DecidableEq, Repr

/-- Het aantal blauwe tekens dat het schip voert (art. 3.14 lid 6 BPR). -/
def Schip.blauw (s : Schip) : Nat := art3_14_lid6_aantal s.stoffen

/-- Art. 2 lid 1 onder a–k: het schip is uitgezonderd. -/
@[artikel "2" 1]
def art2_lid1_uitgezonderd (s : Schip) : Bool :=
  s.zeegaandMetTekens || s.stoffen.contains .ontplofbaar || s.drogeBulkVe03 || s.ontsmetteBulk || s.losseDuwbak || s.passagiers ||
    s.pleziervaartuig || (s.enkelwandigTankschip && !s.stoffen.isEmpty) ||
    ((s.stoffen.contains .brandbaar || s.stoffen.contains .schadelijk) && !s.aangemeld && !s.bunkerschipVlampunt55) ||
    decide (12 < s.tankcontainersBrandbaar) || decide (25 < s.tankcontainersSchadelijk)

/-- Art. 2 lid 1: het schip hoort tot een aangewezen categorie en mag gemengd afmeren. -/
@[artikel "2" 1]
def art2_lid1_aangewezen (s : Schip) : Bool := s.certificaatVanOnderzoek && !art2_lid1_uitgezonderd s

/-- Een vrachtschip en een aangemelde dubbelwandige tanker met schadelijke stoffen mogen meedoen; een jacht en een enkelwandige tanker met lading niet. -/
theorem art2_lid1_voorbeelden :
    art2_lid1_aangewezen {} = true ∧ art2_lid1_aangewezen { stoffen := [.schadelijk] } = true ∧
      art2_lid1_aangewezen { pleziervaartuig := true } = false ∧
      art2_lid1_aangewezen { stoffen := [.schadelijk], enkelwandigTankschip := true } = false ∧
      art2_lid1_aangewezen { enkelwandigTankschip := true } = true := by decide

/-- De grens ligt bij 12 tankcontainers met brandbare en 25 met schadelijke stoffen. -/
theorem art2_lid1_tankcontainers :
    art2_lid1_aangewezen { stoffen := [.brandbaar, .schadelijk], tankcontainersBrandbaar := 12, tankcontainersSchadelijk := 25 } = true ∧
      art2_lid1_aangewezen { stoffen := [.brandbaar], tankcontainersBrandbaar := 13 } = false ∧
      art2_lid1_aangewezen { stoffen := [.schadelijk], tankcontainersSchadelijk := 26 } = false := by decide

/-- Art. 2 lid 3 onder c en d: een ligplaats bij kwetsbare gebouwen of locaties (bijlage VI Besluit kwaliteit leefomgeving), of een zone langs een
doorgaande vaarweg. -/
@[artikel "2" 3]
structure Ligplaatszone where
  /-- Afstand in meters tot het dichtstbijzijnde (zeer) kwetsbare gebouw of de dichtstbijzijnde kwetsbare locatie. -/
  afstandKwetsbaar : Nat
  /-- Hoeveel tankschepen met giftige stoffen (ADN 2.2.61) er tegelijk naast elkaar liggen. -/
  tankschepenGiftig : Nat
  deriving DecidableEq, Repr

/-- Art. 2 lid 3 onder c: de zone mag voor gemengd afmeren worden aangewezen. -/
@[artikel "2" 3]
def art2_lid3_magAanwijzen (z : Ligplaatszone) : Bool := decide (25 ≤ z.afstandKwetsbaar) && decide (z.tankschepenGiftig ≤ 8)

/-- Art. 2 lid 4: de bevoegde autoriteit trekt de aanwijzing in als de zone niet langer voldoet. -/
@[artikel "2" 4]
def art2_lid4_moetIntrekken (nu : Ligplaatszone) : Bool := !art2_lid3_magAanwijzen nu

/-- **Een nieuw huis langs de kade kan de ligplaats kosten.** Komt er binnen 25 meter een kwetsbaar gebouw bij, dan moet de aanwijzing eraf, ook al
verandert er aan de schepen niets. -/
theorem art2_lid4_nieuwHuis (z : Ligplaatszone) (afstand : Nat) (h : afstand < 25) :
    art2_lid4_moetIntrekken { z with afstandKwetsbaar := afstand } = true := by
  simp [art2_lid4_moetIntrekken, art2_lid3_magAanwijzen]; omega

/-- Acht tankers met giftige stoffen naast elkaar mag, een negende kost de aanwijzing; en 25 meter afstand is net genoeg. -/
theorem art2_lid3_grens :
    art2_lid4_moetIntrekken ⟨25, 8⟩ = false ∧ art2_lid4_moetIntrekken ⟨25, 9⟩ = true ∧ art2_lid4_moetIntrekken ⟨24, 8⟩ = true := by decide

/-- Art. 2 lid 5: de borden bij de ligplaats: E.5.2 of E.7, met daaronder F.4 met de tekst "Gemengd afmeren". -/
@[artikel "2" 5]
def art2_lid5_borden : List String := ["E.5.2", "E.7", "F.4"]

/-- De borden bestaan in bijlage 7 van het BPR. -/
theorem art2_lid5_bordenBestaan : art2_lid5_borden.all (fun c => (teken? c).isSome) = true := by decide

/-- Art. 3 lid 1: wat er op of met een gemengd afgemeerd schip gebeurt. -/
@[artikel "3" 1]
inductive Activiteit where
  /-- a: hijsen over een schip langszij heen. -/
  | hijsen
  /-- b: werk dat vonken kan geven. -/
  | vonken (vonkarmGereedschap : Bool)
  /-- c: het schip verlaten zonder bemanningslid dat het kan verhalen. -/
  | onbemandAchterlaten
  /-- d: brandstof bunkeren. -/
  | bunkeren (gasolieOfStookolie : Bool)
  /-- e: open vuur of roken; alleen binnen, met deuren en ramen dicht. -/
  | vuurOfRoken (binnenMetAllesDicht : Bool)
  /-- f: op een tankschip monsters nemen via een open opening, ventileren met schepen langszij, tanks schoonmaken of openen. -/
  | tankwerk
  /-- g: laden of lossen. -/
  | ladenOfLossen
  /-- h: de walstroomkabel door de ladingzone of beschermde zone van een buurschip. -/
  | walstroomkabelLangsLading
  /-- i: door de ladingzone van een buurschip lopen. -/
  | doorLadingzone (enigeWegNaarDeWal : Bool)
  /-- j: hinder of overlast voor schepen ernaast. -/
  | overlast
  /-- k: ventilatieopeningen van ladingtankruimten naast de woning of het stuurhuis van een buurschip. -/
  | openingenNaastWoning
  /-- l: de woning, het stuurhuis en de machinekamer van een buurschip naast de ladingzone van een schip met blauwe tekens. -/
  | woningNaastLadingzone
  /-- m: een kind jonger dan 14 jaar zonder volwassene door de ladingzone van een schip met tekens. -/
  | kindDoorLadingzone (leeftijd : Nat) (volwassene : Bool)
  /-- n: ramen en deuren van woning, stuurhuis en machinekamer open. -/
  | ramenOpen
  deriving DecidableEq, Repr

/-- Art. 3 lid 2–4: wat een verbod opheft. -/
@[artikel "3"]
structure Vrijstelling where
  /-- Lid 2: bij de aanwijzing is bepaald dat onderdeel f niet geldt, en aan de extra eisen is voldaan. -/
  tankwerkToegestaan : Bool := false
  /-- Lid 3: ontheffing van onderdeel c voor een schip direct aan de steiger, met de gegevens van iemand die er binnen een uur kan zijn. -/
  onbemandToegestaan : Bool := false
  /-- Lid 4: het schip wordt geschut. -/
  bijSchutten : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3 lid 1–4: de activiteit is verboden. -/
@[artikel "3"]
def art3_verboden (v : Vrijstelling) : Activiteit → Bool
  | .hijsen | .ladenOfLossen | .walstroomkabelLangsLading | .overlast | .ramenOpen => true
  | .vonken arm => !arm
  | .onbemandAchterlaten => !v.onbemandToegestaan
  | .bunkeren gasolie => !gasolie
  | .vuurOfRoken binnen => !binnen
  | .tankwerk => !v.tankwerkToegestaan
  | .doorLadingzone enige => !enige
  | .openingenNaastWoning | .woningNaastLadingzone => !v.bijSchutten
  | .kindDoorLadingzone leeftijd volwassene => decide (leeftijd < 14) && !volwassene

/-- **In de sluis mag een woonkamer naast een ladingtank liggen, laden mag nooit.** Lid 4 heft bij het schutten alleen onderdeel k en l op. -/
theorem art3_lid4_alleenLigging (v : Vrijstelling) (a : Activiteit) :
    art3_verboden { v with bijSchutten := true } a = true → art3_verboden v a = true := by
  cases a <;> simp [art3_verboden]

/-- Een kind van 13 mag niet alleen over een tanker naar de wal, een kind van 14 wel, maar alleen als er geen andere weg is. -/
theorem art3_lid1_kind :
    art3_verboden {} (.kindDoorLadingzone 13 false) = true ∧ art3_verboden {} (.kindDoorLadingzone 14 false) = false ∧
      art3_verboden {} (.kindDoorLadingzone 13 true) = false ∧ art3_verboden {} (.doorLadingzone false) = true := by decide

/-- LNG bunkeren is bij gemengd afmeren altijd verboden, want onderdeel d laat alleen gasolie en stookolie toe. -/
theorem art3_lid1_geenLng (v : Vrijstelling) : art3_verboden v (.bunkeren false) = true := rfl

end Wetgeving.RegelingGemengdAfmeren
