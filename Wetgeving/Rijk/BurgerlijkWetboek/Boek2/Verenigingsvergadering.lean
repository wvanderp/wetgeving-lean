import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Vereniging

/-!
# Burgerlijk Wetboek Boek 2: de algemene vergadering en wijziging van de statuten

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 2:39 lid 1: de statuten kunnen een afgevaardigdenvergadering instellen.
De afgevaardigden komen uit de leden en ieder lid moet aan de verkiezing kunnen
deelnemen. De drempels voor kandidaten zijn die van art. 2:37 lid 5. Wie in deze vergadering stemt, zegt `AlvDeelnemer.stemmen`. -/
@[artikel "2:39" 1]
def art2_39_afgevaardigden (statutenRegelenWijzeEnAantal doorEnUitLeden deelnameElkLid : Bool)
    (drempels : Option (Nat × Nat × Nat × Nat)) : Bool :=
  statutenRegelenWijzeEnAantal && doorEnUitLeden && deelnameElkLid &&
    drempels.all (fun (voorstellen, kiezers, stemmen, uitgebracht) => art2_37_drempels voorstellen kiezers stemmen uitgebracht)

-- Art. 2:39 lid 1, derde zin: art. 2:37 lid 4 en 5 gelden ook als de leden afgevaardigden kiezen.
attribute [artikel "2:39" 1] Doorbraakstemming.doorbreekt art2_37_benoemdOpVoordracht art2_37_kanKandidaatStellen

/-- Art. 2:39 lid 2: een statutair referendum schorst de uitvoering van het
betrokken besluit zolang de uitslag niet vaststaat. -/
@[artikel "2:39" 2]
def art2_39_uitvoeringGeschorst (statutenSchrijvenReferendumVoor uitslagBekend : Bool) : Bool :=
  statutenSchrijvenReferendumVoor && !uitslagBekend

/-- Art. 2:40: de restbevoegdheid ligt bij de algemene vergadering. Met
voorkennis van het bestuur kan een unaniem besluit van alle leden of
afgevaardigden ook buiten de vergadering haar kracht hebben. -/
@[artikel "2:40" 1, artikel "2:40" 2]
def art2_40_bevoegdheidEnBesluit (opgedragenAanAnder alleLedenOfAfgevaardigdenStemmenIn voorkennisBestuur : Bool) : Bool × Bool :=
  (!opgedragenAanAnder, alleLedenOfAfgevaardigdenStemmenIn && voorkennisBestuur)

/-- Een te hoge statutaire voordrachtsdrempel geldt ook niet voor afgevaardigden, en ook daar is één naam op een
bindende lijst gekozen, tenzij twee derde de lijst opzij zet.
Een referendum schorst de uitvoering, en voor een besluit buiten de vergadering
is alleen unanimiteit onvoldoende zonder voorkennis van het bestuur. -/
theorem art2_39_en_40_referendum :
    art2_39_afgevaardigden true true true (some (2, 10, 6, 9)) = true ∧
    art2_39_afgevaardigden true true true (some (3, 10, 6, 9)) = false ∧
    art2_39_afgevaardigden true true true none = true ∧ art2_39_afgevaardigden false true true none = false ∧ art2_39_afgevaardigden true false true none = false ∧
    art2_39_afgevaardigden true true false none = false ∧
    art2_37_benoemdOpVoordracht true true 1
      (some { voor := 5, uitgebracht := 9, maximaal := 9, mogelijk := 9 }) true false = true ∧
    art2_37_benoemdOpVoordracht true true 1
      (some { voor := 6, uitgebracht := 9, maximaal := 9, mogelijk := 9 }) true false = false ∧
    art2_39_uitvoeringGeschorst true false = true ∧
    art2_39_uitvoeringGeschorst true true = false ∧
    art2_40_bevoegdheidEnBesluit false true false = (true, false) ∧
    art2_40_bevoegdheidEnBesluit true true true = (false, true) := by decide

/-- Art. 2:41 lid 1: het bestuur roept bijeen als het dat wenselijk vindt of de
wet of statuten het verlangen. De statuten kunnen ook anderen bevoegd maken. -/
@[artikel "2:41" 1]
def art2_41_gewoneOproep (isBestuur wenselijk wetOfStatutenVerplichten anderStatutairBevoegd : Bool) : Bool :=
  (isBestuur && (wenselijk || wetOfStatutenVerplichten)) || anderStatutairBevoegd

/-- Art. 2:41 lid 2–4: het schriftelijke verzoek van ten minste een tiende van
de stemmen of de kleinere statutaire drempel verplicht tot vergadering binnen
vier weken. Bij uitblijven van gevolg binnen veertien dagen kunnen verzoekers
onder de wettelijke voorwaarden zelf bijeenroepen. -/
@[artikel "2:41" 2, artikel "2:41" 3, artikel "2:41" 4]
def art2_41_verzoek (verzoekOp vandaag : Dag) (stemmenVerzoekers alleStemmen : Nat)
    (lagereDrempel : Option Nat) (schriftelijk elektronisch statutenSluitenElektronischUit
      tijdigGevolg statutenRegelenAndereOproep : Bool) : Option Dag × Bool :=
  let minimum := min ((alleStemmen + 9) / 10) (lagereDrempel.getD alleStemmen)
  let verzoekGeldig := (schriftelijk || (elektronisch && !statutenSluitenElektronischUit)) &&
    decide (0 < stemmenVerzoekers ∧ minimum ≤ stemmenVerzoekers)
  let einddag := AlgemeneTermijnenwet.einddag verzoekOp (.weken 4)
  let reactiedag := AlgemeneTermijnenwet.einddag verzoekOp (.dagen 14)
  (if verzoekGeldig then einddag else none,
    verzoekGeldig && !tijdigGevolg && !statutenRegelenAndereOproep && reactiedag.any (· < vandaag))

/-- Hoe verzoekers de algemene vergadering zelf bijeenroepen. -/
@[artikel "2:41" 3]
inductive Verzoekersoproep where
  | zoalsHetBestuur
  /-- "bij advertentie in ten minste één ter plaatse waar de vereniging gevestigd is, veelgelezen dagblad" -/
  | advertentieVeelgelezenDagblad
  | anders
  deriving DecidableEq, Repr

/-- Art. 2:41 lid 3: de verzoekers riepen geldig bijeen: zij mochten het zelf (de tweede uitkomst van `art2_41_verzoek`) en deden het op
een van de twee wijzen. Wie de vergadering dan leidt, zegt `art2_38_leider`. -/
@[artikel "2:41" 3]
def art2_41_verzoekersRiepenBijeen (verzoek : Option Dag × Bool) (wijze : Verzoekersoproep) : Bool :=
  verzoek.2 && wijze != .anders

/-- Art. 2:41 lid 5: oproepen kan elektronisch, met een leesbaar en reproduceerbaar bericht "aan het adres van het lid of de afgevaardigde".
De statuten kunnen dat uitsluiten. Sinds 2027 hoeft het lid er niet mee in te stemmen en het adres niet voor dit doel te hebben opgegeven;
het oude recht staat in `art2_41_magElektronischOproepen2026`. -/
@[artikel "2:41" 5]
def art2_41_magElektronischOproepen (leesbaar reproduceerbaar naarZijnAdres statutenAnders : Bool) : Bool :=
  leesbaar && reproduceerbaar && naarZijnAdres && !statutenAnders

/-- Tien van honderd stemmen volstaan voor het oproepverzoek. De verzoekers
mogen pas na de reactietermijn zelf oproepen. Een advertentie in de plaatselijke krant is goed, een briefje in de kantine niet.
Een mail naar het adres van een ander is geen oproeping. -/
theorem art2_41_tienStemmen :
    let d := Datum.nr ⟨2026, 9, 1⟩
    art2_41_verzoek d (d + 14) 10 100 none false true false false false = (some (d + 28), false) ∧
    art2_41_verzoek d (d + 15) 10 100 none false true false false false = (some (d + 28), true) ∧
    art2_41_verzoek d (d + 15) 9 100 none false true false false false = (none, false) ∧
    art2_41_verzoek d (d + 15) 9 100 (some 8) true false false false false = (some (d + 28), true) ∧
    art2_41_verzoekersRiepenBijeen (art2_41_verzoek d
      (d + 15) 10 100 none false true false false false) .advertentieVeelgelezenDagblad = true ∧
    art2_41_verzoekersRiepenBijeen (art2_41_verzoek d
      (d + 15) 10 100 none false true false false false) .zoalsHetBestuur = true ∧
    art2_41_verzoekersRiepenBijeen (art2_41_verzoek d
      (d + 15) 10 100 none false true false false false) .anders = false ∧
    art2_41_verzoekersRiepenBijeen (art2_41_verzoek d
      (d + 14) 10 100 none false true false false false) .zoalsHetBestuur = false ∧
    art2_41_verzoek d (d + 15) 10 100 none false true true false false = (none, false) ∧
    art2_41_verzoek d (d + 15) 1 10 none true false false false false = (some (d + 28), true) ∧
    art2_41_verzoek d (d + 15) 0 10 (some 0) true false false false false = (none, false) ∧
    art2_41_gewoneOproep true false true false = true ∧ art2_41_gewoneOproep true false false false = false ∧
    art2_41_gewoneOproep false true true false = false ∧ art2_41_gewoneOproep false false false true = true ∧
    art2_41_magElektronischOproepen true true true false = true ∧ art2_41_magElektronischOproepen true true true true = false ∧
    art2_41_magElektronischOproepen true true false false = false ∧ art2_41_magElektronischOproepen false true true false = false ∧
    art2_41_magElektronischOproepen true false true false = false := by decide +kernel

/-- Art. 2:42 lid 1–3: de vergadering over een statutenwijziging is goed voorbereid. De oproeping noemt het voorstel, ten minste zeven
dagen vooraf. Een afschrift met de woordelijke wijziging ligt ten minste vijf dagen vooraf, tot na afloop van de dag van de vergadering,
"op een daartoe geschikte plaats" ter inzage. Voor afdelingen en afgevaardigden geldt die zin niet: zij kennen het voorstel ten minste
veertien dagen vooraf. Zijn allen er of vertegenwoordigd en is het besluit unaniem, dan geldt dit alles niet. -/
@[artikel "2:42" 1, artikel "2:42" 2, artikel "2:42" 3]
def art2_42_voorbereiding (voorstelVermeld helemaalVertegenwoordigd unaniem metAfdelingenOfAfgevaardigden
    afschriftWoordelijk geschiktePlaats inzageTotNaDag : Bool) (dagenOproep dagenInzageOfKennis : Nat) : Bool :=
  (helemaalVertegenwoordigd && unaniem) || (voorstelVermeld && decide (7 ≤ dagenOproep) &&
    if metAfdelingenOfAfgevaardigden then decide (14 ≤ dagenInzageOfKennis)
    else afschriftWoordelijk && geschiktePlaats && inzageTotNaDag && decide (5 ≤ dagenInzageOfKennis))

/-- De statutaire bepaling die de vergadering wil wijzigen. -/
@[artikel "2:43" 1, artikel "2:43" 2, artikel "2:43" 3, artikel "2:43" 4]
inductive TeWijzigenBepaling where
  | gewoon
  /-- Lid 2: de statuten sluiten wijziging van deze bepaling uit. -/
  | uitgesloten
  /-- Lid 3: deze bepaling beperkt zelf de wijziging van een andere. `gelijkeBeperking`: die beperking is nu ook in acht genomen. -/
  | beperktAndere (gelijkeBeperking : Bool)
  /-- Lid 4: deze bepaling sluit zelf de wijziging van een andere uit. -/
  | sluitAndereUit
  deriving DecidableEq, Repr

/-- Art. 2:43 lid 1–4: een wijziging vraagt twee derde van de uitgebrachte stemmen, tenzij de statuten anders bepalen
(`statutaireEisVoldaan`). Is wijziging uitgesloten, of wil men de bepaling die uitsluit zelf wijzigen, dan zijn "algemene stemmen in een
vergadering, waarin alle leden of afgevaardigden aanwezig of vertegenwoordigd zijn" nodig. -/
@[artikel "2:43" 1, artikel "2:43" 2, artikel "2:43" 3, artikel "2:43" 4]
def art2_43_besluit (voor uitgebracht : Nat) (voltallig : Bool) (statutaireEisVoldaan : Option Bool)
    (bepaling : TeWijzigenBepaling := .gewoon) : Bool :=
  let meerderheid := statutaireEisVoldaan.getD (decide (2 * uitgebracht ≤ 3 * voor))
  decide (0 < uitgebracht) && match bepaling with
    | .gewoon => meerderheid
    | .uitgesloten | .sluitAndereUit => voltallig && voor == uitgebracht
    | .beperktAndere gelijkeBeperking => gelijkeBeperking && meerderheid

/-- Art. 2:42 lid 4: het besluit tot ontbinding vraagt dezelfde voorbereiding als een statutenwijziging (`voorbereid`, volgens
`art2_42_voorbereiding`) en dezelfde meerderheid (art. 2:43 lid 1), of eenstemmigheid als de statuten ontbinding uitsluiten (lid 2). -/
@[artikel "2:42" 4]
def art2_42_ontbinding (voorbereid : Bool) (voor uitgebracht : Nat) (voltallig ontbindingUitgesloten : Bool)
    (statutaireEisVoldaan : Option Bool) : Bool :=
  voorbereid && art2_43_besluit voor uitgebracht voltallig statutaireEisVoldaan
    (if ontbindingUitgesloten then .uitgesloten else .gewoon)

/-- Art. 2:43 lid 5 en 6: bij volledige rechtsbevoegdheid treedt de
statutenwijziging na de notariële akte in werking. Bij volledige rechtsbevoegdheid
of bij eerder neergelegde statuten is neerlegging van de wijziging en de
gewijzigde statuten verplicht. -/
@[artikel "2:43" 5, artikel "2:43" 6]
def art2_43_werking (geldigBesluit volledigRechtsbevoegd akteOpgemaakt eerderStatutenNeergelegd : Bool) : Bool × Bool :=
  let werkt := geldigBesluit && (!volledigRechtsbevoegd || akteOpgemaakt)
  (werkt, werkt && (volledigRechtsbevoegd || eerderStatutenNeergelegd))

/-- **Zijn allen er en stemmen allen voor, dan is ook een bepaling te wijzigen die dat uitsluit**, en is de oproeping niet van belang.
Alleen een bepaling die wijziging van een andere beperkt, vraagt ook dan dezelfde beperking, zoals goedkeuring door een ander.
Twee derde volstaat voor gewone bepalingen, en voor zo'n beperkende bepaling als de gelijke beperking in acht is genomen. Een kast op een verkeerde plaats is geen inzage. Afdelingen moeten het voorstel
veertien dagen vooraf kennen; de eisen aan het afschrift gelden voor hen niet. Bij volledige rechtsbevoegdheid werkt de wijziging pas na de
notariële akte. -/
theorem art2_42_en_43_statutenwijziging :
    art2_42_voorbereiding false true true false false false false 0 0 = true ∧
    art2_42_voorbereiding false false true false false false false 0 0 = false ∧
    art2_42_voorbereiding true false false true false false false 7 13 = false ∧
    art2_42_voorbereiding true false false true false false false 7 14 = true ∧
    art2_42_voorbereiding true false false false true true true 7 5 = true ∧
    art2_42_voorbereiding true false false false true true true 6 5 = false ∧
    art2_42_voorbereiding true false false false true true true 7 4 = false ∧
    art2_42_voorbereiding true false false false true false true 7 5 = false ∧
    art2_42_voorbereiding true false false false false true true 7 5 = false ∧
    art2_42_voorbereiding true false false false true true false 7 5 = false ∧
    art2_43_besluit 1 1 false none = true ∧ art2_43_besluit 0 0 true none = false ∧
    art2_43_besluit 6 9 true none = true ∧ art2_43_besluit 5 9 true none = false ∧
    art2_43_besluit 5 9 true (some true) = true ∧
    art2_43_besluit 8 9 true none .uitgesloten = false ∧ art2_43_besluit 9 9 true none .uitgesloten = true ∧
    art2_43_besluit 9 9 false none .uitgesloten = false ∧
    art2_43_besluit 8 9 true none .sluitAndereUit = false ∧ art2_43_besluit 9 9 true none .sluitAndereUit = true ∧
    art2_43_besluit 9 9 false (some true) .sluitAndereUit = false ∧
    art2_43_besluit 9 9 true none (.beperktAndere false) = false ∧ art2_43_besluit 9 9 true none (.beperktAndere true) = true ∧
   
    art2_43_besluit 6 9 false none (.beperktAndere true) = true ∧
    art2_43_werking (art2_43_besluit 6 9 true none) true false false = (false, false) ∧
    art2_43_werking true true true false = (true, true) ∧
    art2_43_werking true false false true = (true, true) ∧
    art2_43_werking true false false false = (true, false) := by decide

/-- **Een vereniging opheffen is even moeilijk als haar statuten wijzigen**: twee derde van de stemmen, op een vergadering waarvoor met dat
voorstel is opgeroepen. Sluiten de statuten het uit, dan moet iedereen er zijn en voorstemmen. -/
theorem art2_42_opheffen (voltallig : Bool) :
    let goed := art2_42_voorbereiding true false false false true true true 7 5
    let teLaat := art2_42_voorbereiding true false false false true true true 6 5
    art2_42_ontbinding goed 6 9 voltallig false none = true ∧
    art2_42_ontbinding goed 5 9 voltallig false none = false ∧
    art2_42_ontbinding teLaat 6 9 voltallig false none = false ∧
    art2_42_ontbinding goed 8 9 voltallig true none = false ∧
    art2_42_ontbinding goed 9 9 voltallig true none = voltallig := by cases voltallig <;> decide

end Wetgeving.BurgerlijkWetboek
