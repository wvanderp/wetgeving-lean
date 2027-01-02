import Basis.Verwijzing
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Verblijf

/-!
# Besluit uitvoering Wav 2022, art. 2.1, 2.2 en 2.7: kennismigrant, blauwe kaart en startende onderneming, en de feiten voor alle categorieën

Bron: BWBR0046078, toestand 1 januari 2027. <https://wetten.overheid.nl/BWBR0046078/2027-01-01>

De maandbedragen zonder vakantiebijslag volgen Stcrt. 2025, 43553 (2026) en Stcrt. 2026, 43045 (2027).
De datum bepaalt welke bedragen worden gebruikt. Voor dagen buiten deze twee jaren rekent dit model
met het dichtstbijzijnde uitgewerkte jaar.

Uitgewerkt zijn de categorieën die van de verblijfstitel afhangen en die in een openbare inrichting
of seksbedrijf kunnen voorkomen. De categorieën voor bijzondere werkzaamheden (de rest van hoofdstuk
2 en hoofdstukken 3–5) zijn één feit, `andereCategorie`.
-/

namespace Wetgeving.BesluitUitvoeringWav2022

open Wetgeving.Vreemdelingenwet2000

/-- De nieuwe loonbedragen gelden vanaf 1 januari 2027 (Stcrt. 2026, 43045, onderdeel I). -/
def loonbedragen2027Vanaf : Dag := Datum.nr ⟨2027, 1, 1⟩

/-- Het loon van een kennismigrant, in euro per maand en zonder vakantiebijslag. -/
structure Kennismigrantloon where
  leeftijd : Nat
  bedrag : Nat
  /-- Onder 2°: hij voldoet aan de voorwaarden voor een zoekjaar (art. 3.42 Vreemdelingenbesluit 2000). -/
  zoekjaar : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2.1 lid 1 onder a en lid 5: het loon dat ten minste is overeengekomen,
volgens de bedragen op de toepasselijke loonpeildag. -/
@[artikel "2.1" 1, artikel "2.1" 5]
def art2_1_minimum (leeftijd : Nat) (zoekjaar : Bool) (loonpeildag : Dag := loonbedragen2027Vanaf) : Nat :=
  if loonbedragen2027Vanaf ≤ loonpeildag then
    if zoekjaar then 3241 else if leeftijd < 30 then 4523 else 6168
  else
    if zoekjaar then 3122 else if leeftijd < 30 then 4357 else 5942

/-- Art. 2.1 lid 1 onder a: het loon is hoog genoeg. -/
@[artikel "2.1" 1]
def Kennismigrantloon.genoeg (l : Kennismigrantloon) (loonpeildag : Dag := loonbedragen2027Vanaf) : Bool :=
  decide (art2_1_minimum l.leeftijd l.zoekjaar loonpeildag ≤ l.bedrag)

/-- Bij een toets aan de leeftijdscategorie scheelt de grens van dertig jaar in 2027 € 1.645
per maand. Het verlaagde zoekjaarbedrag hangt niet af van de leeftijd. -/
theorem art2_1_dertig :
    art2_1_minimum 30 false - art2_1_minimum 29 false = 1645 ∧
    art2_1_minimum 30 true = art2_1_minimum 29 true ∧
    Kennismigrantloon.genoeg ⟨29, 4523, false⟩ = true ∧
    Kennismigrantloon.genoeg ⟨30, 4523, false⟩ = false := by decide

/-- De drie loongrenzen veranderen precies bij de jaarwisseling. -/
theorem art2_1_jaarwisseling :
    let oud := Datum.nr ⟨2026, 12, 31⟩
    let nieuw := Datum.nr ⟨2027, 1, 1⟩
    [art2_1_minimum 29 false oud, art2_1_minimum 30 false oud, art2_1_minimum 29 true oud] =
      [4357, 5942, 3122] ∧
    [art2_1_minimum 29 false nieuw, art2_1_minimum 30 false nieuw, art2_1_minimum 29 true nieuw] =
      [4523, 6168, 3241] := by decide +kernel

/-- Art. 2.2: de feiten over het werk van een houder van een Europese blauwe kaart. -/
@[artikel "2.2" 1]
structure Blauwekaartbaan where
  /-- Lid 1 onder a: relevante hogere beroepskwalificaties. -/
  hogereKwalificaties : Bool
  /-- Vast brutoloon in euro per maand, zonder vakantiebijslag. -/
  bedrag : Nat
  /-- Lid 1 onder b: een getuigschrift van hoger onderwijs, hooguit drie jaar voor de aanvraag behaald. -/
  pasAfgestudeerd : Bool := false
  /-- Lid 6: de kaart is verlengd terwijl de eerste drie jaar nog lopen, of binnen 24 maanden na de eerste kaart. -/
  vroegVerlengd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2.2 lid 1 onder b, lid 6 en 7: het loon dat ten minste nodig is.
Na een vroege verlenging blijft het verlaagde criterium gelden voor wie het al had. -/
@[artikel "2.2" 1, artikel "2.2" 6, artikel "2.2" 7]
def Blauwekaartbaan.minimum (b : Blauwekaartbaan) (hadLaagBedrag : Bool := false)
    (loonpeildag : Dag := loonbedragen2027Vanaf) : Nat :=
  let laag := b.pasAfgestudeerd || (b.vroegVerlengd && hadLaagBedrag)
  if loonbedragen2027Vanaf ≤ loonpeildag then
    if laag then 4935 else 6168
  else
    if laag then 4754 else 5942

/-- De gewone blauwekaartgrens is gelijk aan die voor kennismigranten vanaf dertig jaar.
De verlaagde grens geldt bij een vroege verlenging ook als het diploma intussen ouder is. -/
theorem art2_2_bedragen :
    let oud := Datum.nr ⟨2026, 12, 31⟩
    let nieuw := Datum.nr ⟨2027, 1, 1⟩
    let b : Blauwekaartbaan := ⟨true, 0, false, false⟩
    let verlengd := { b with vroegVerlengd := true }
    b.minimum false oud = art2_1_minimum 30 false oud ∧
    b.minimum false nieuw = art2_1_minimum 30 false nieuw ∧
    verlengd.minimum true oud = 4754 ∧ verlengd.minimum true nieuw = 4935 ∧
    verlengd.minimum false nieuw = 6168 ∧
    { b with pasAfgestudeerd := true }.minimum false nieuw = 4935 := by decide +kernel

/-- Art. 2.7: werk voor een startende, innovatieve onderneming. -/
@[artikel "2.7" 1, artikel "2.7" 2, artikel "2.7" 4]
structure Startupbaan where
  arbeidsovereenkomst : Bool := true
  /-- Lid 1: oordeel van de minister van Justitie en Veiligheid. -/
  startendEnInnovatief : Bool := true
  /-- Brutoloon in euro per maand, zonder vakantiebijslag. -/
  bedrag : Nat
  /-- Lid 1 onder b: de medewerker krijgt het vereiste aandeel in de onderneming. -/
  medewerkersparticipatie : Bool := true
  /-- Lid 2: werknemers op het moment van de beoordeling. -/
  werknemers : Nat
  /-- Lid 4: vreemdelingen die op grond van dit artikel voor de onderneming werken, hijzelf meegeteld. -/
  vreemdelingen : Nat := 1
  /-- Hij werkte al op 31 mei 2028 op grond van dit artikel (art. 13.3 lid 3 onder a). -/
  alBezigVoorVerval : Bool := false
  deriving DecidableEq, Repr

/-- Art. 13.3 lid 2: vanaf deze dag vervallen art. 2.7 en art. 7.1 onder a 6°. -/
@[artikel "13.3" 2]
def art13_3_vervalt : Datum := ⟨2028, 6, 1⟩

/-- Art. 13.3 lid 3: de laatste dag voor wie er al gebruik van maakte. -/
@[artikel "13.3" 3]
def art13_3_uitloop : Datum := ⟨2029, 5, 31⟩

/-- Art. 13.3 lid 2 en 3: de proef met startende ondernemingen geldt nog op dag `d`. -/
@[artikel "13.3" 2, artikel "13.3" 3]
def art13_3_proefGeldt (d : Dag) (alBezig : Bool) : Bool :=
  decide (d < art13_3_vervalt.nr) || (alBezig && decide (d ≤ art13_3_uitloop.nr))

/-- Art. 2.7 lid 1 onder a en lid 5: het minimumloon in euro per maand,
met ingang van 1 januari 2027 geïndexeerd. -/
@[artikel "2.7" 1, artikel "2.7" 5]
def art2_7_minimum (d : Dag) : Nat := if loonbedragen2027Vanaf ≤ d then 3241 else 3122

/-- Art. 2.7 lid 1, 2 en 4: het verbod geldt niet. -/
@[artikel "2.7" 1, artikel "2.7" 2, artikel "2.7" 4]
def art2_7_vrijgesteld (d : Dag) (s : Startupbaan) : Bool :=
  art13_3_proefGeldt d s.alBezigVoorVerval && s.arbeidsovereenkomst && s.startendEnInnovatief && s.medewerkersparticipatie &&
    decide (art2_7_minimum d ≤ s.bedrag) && decide (s.werknemers ≤ 15) && decide (s.vreemdelingen ≤ 5)

/-- Met het bekende loonbedrag is voor wie op 1 juni 2028 nieuw begint de proef afgelopen.
Wie al onder de regeling werkte, heeft nog een jaar. -/
theorem art2_7_afloop (alBezig : Bool) :
    let s : Startupbaan := { bedrag := 3241, werknemers := 15, alBezigVoorVerval := alBezig }
    art2_7_vrijgesteld (Datum.nr ⟨2028, 5, 31⟩) s = true ∧ art2_7_vrijgesteld (Datum.nr ⟨2028, 6, 1⟩) s = alBezig ∧
      art2_7_vrijgesteld (Datum.nr ⟨2029, 5, 31⟩) s = alBezig ∧ art2_7_vrijgesteld (Datum.nr ⟨2029, 6, 1⟩) s = false := by
  cases alBezig <;> decide +kernel

/-- De loongrens is die van een pas afgestudeerde kennismigrant, ongeacht de leeftijd. Een zestiende werknemer of zesde vreemdeling is te veel. -/
theorem art2_7_grenzen (d : Dag) (h : d < art13_3_vervalt.nr) (leeftijd : Nat) :
    let s : Startupbaan := { bedrag := art2_1_minimum leeftijd true d, werknemers := 15, vreemdelingen := 5 }
    art2_7_vrijgesteld d s = true ∧ art2_7_vrijgesteld d { s with werknemers := 16 } = false ∧
      art2_7_vrijgesteld d { s with vreemdelingen := 6 } = false := by
  by_cases hd : loonbedragen2027Vanaf ≤ d <;>
    simp [art2_7_vrijgesteld, art13_3_proefGeldt, h, art2_1_minimum, art2_7_minimum, hd]

/-- Een startupbaan op de grens van 2026 voldoet vanaf 1 januari 2027 pas met het nieuwe bedrag. -/
theorem art2_7_loonJaarwisseling :
    let oud := Datum.nr ⟨2026, 12, 31⟩
    let nieuw := Datum.nr ⟨2027, 1, 1⟩
    let s : Startupbaan := { bedrag := 3122, werknemers := 15 }
    art2_7_vrijgesteld oud s = true ∧ art2_7_vrijgesteld nieuw s = false ∧
    art2_7_vrijgesteld nieuw { s with bedrag := 3240 } = false ∧
    art2_7_vrijgesteld nieuw { s with bedrag := 3241 } = true := by decide +kernel

/-- Een aanwijzing op grond van art. 7.10 in de ministeriële regeling (Regeling uitvoering Wav 2022, bijlage I, onder 3.5b en bij de vrije beroepen). -/
@[artikel "7.10" 1]
inductive Aanwijzing7_10 where
  /-- Lid 1 onder a: de vreemdeling heeft zelf een vergunning op grond van art. 3.4 lid 4 Vreemdelingenbesluit 2000. -/
  | houder
  /-- Lid 1 onder b: hij is gezinslid van zo iemand, zoals van een Britse grenswachter in Nederland. -/
  | gezinslid
  deriving DecidableEq, Repr

/-- Feiten over de arbeid en de vreemdeling. -/
structure Categoriefeiten where
  /-- Art. 8.1: geheel of ten dele seksuele handelingen met of voor derden. -/
  seksueleHandelingen : Bool := false
  /-- Art. 2.1 lid 1 a: het loon als kennismigrant. -/
  kennismigrantloon : Option Kennismigrantloon := none
  /-- Art. 2.1 lid 2 en 6: de werkgever is erkend referent en betaalt marktconform. -/
  erkendEnMarktconform : Bool := false
  /-- Art. 2.2: het werk als houder van een Europese blauwe kaart. -/
  blauwekaartbaan : Option Blauwekaartbaan := none
  /-- Art. 2.2 lid 6: hij werkte eerder al voor het lage bedrag. -/
  hadLaagBlauwekaartbedrag : Bool := false
  /-- Peildag van de loonnorm voor de kennismigrant of blauwe kaart. Zonder ingevulde peildag telt
  de dag waarop de vrijstelling wordt beoordeeld. -/
  loonpeildag : Option Dag := none
  /-- Art. 2.7. -/
  startupbaan : Option Startupbaan := none
  /-- Art. 7.10: de ministeriële regeling wijst zijn groep aan, en aan haar voorwaarden is voldaan. -/
  aangewezen7_10 : Option Aanwijzing7_10 := none
  /-- Art. 2.1 lid 4 a en b: betaald voetbal of geestelijke. -/
  beroepsvoetballerOfGeestelijke : Bool := false
  /-- Art. 6.3 of 6.4: geldige sticker in het paspoort met de daar genoemde aantekening, en aan de
  overige voorwaarden is voldaan. -/
  geldigeSticker : Bool := false
  /-- Art. 6.5 lid 1: valt onder art. 3.1a lid 1 a–e Vreemdelingenbesluit 2000 (tijdelijke
  bescherming). -/
  tijdelijkeBescherming : Bool := false
  arbeidsovereenkomst : Bool := false
  /-- Art. 6.5 lid 2: de ministeriële regeling laat dit ook als zelfstandige toe. -/
  tijdelijkeBeschermingZelfstandigeToegestaan : Bool := false
  /-- Art. 7.8 en 7.9: vrijwilligerswerk of arbeid bij een strafrechtelijke veroordeling. -/
  vrijwilligOfStrafrechtelijk : Bool := false
  /-- Een andere categorie van hoofdstukken 2–5, met al haar voorwaarden. -/
  andereCategorie : Bool := false
  deriving DecidableEq, Repr

/-- Heeft de vreemdeling op dag `d` een geldige vergunning waarvoor `p` geldt? -/
def heeft (v : Verblijf) (d : Dag) (p : Vergunningsoort → Bool) : Bool :=
  v.vergunningen.any fun x => x.geldtOp d && p x.soort

/-- Art. 2.1 lid 1, aanhef: de gronden van rechtmatig verblijf die meetellen. -/
@[artikel "2.1" 1]
def art2_1_verblijfsgrond : List Grond := [.a, .b, .d, .e, .k, .l]

/-- Art. 2.1 lid 1 a, 2, 4 en 6: kennismigrant met een vergunning, die rechtmatig verblijft. -/
@[artikel "2.1" 1, artikel "2.1" 2, artikel "2.1" 4, artikel "2.1" 6]
def art2_1_kennismigrant (v : Verblijf) (d : Dag) (f : Categoriefeiten) : Bool :=
  heeft v d (· == .regulierBepaald .kennismigrant) && (art8_gronden v d).any art2_1_verblijfsgrond.contains &&
    f.kennismigrantloon.any (·.genoeg (f.loonpeildag.getD d)) && f.erkendEnMarktconform && !f.beroepsvoetballerOfGeestelijke && !f.seksueleHandelingen

/-- **Een kennismigrant die ongewenst is verklaard, mag niet meer zonder vergunning werken**, ook als zijn verblijfsvergunning nog niet is ingetrokken. -/
theorem art2_1_ongewenst (v : Verblijf) (d : Dag) (f : Categoriefeiten) (h : v.ongewenstVerklaard = true)
    (hp : v.procedure.any (·.isAsielaanvraag) = false) : art2_1_kennismigrant v d f = false := by
  have h := art67_lid3_alleenAsielaanvraag v d h hp
  simp [art8_rechtmatigVerblijf] at h
  simp [art2_1_kennismigrant, h]

/-- Art. 2.2 lid 1 en 6: houder van een Nederlandse Europese blauwe kaart. -/
@[artikel "2.2" 1, artikel "2.2" 6]
def art2_2_blauweKaart (v : Verblijf) (d : Dag) (f : Categoriefeiten) : Bool :=
  heeft v d (· == .regulierBepaald .europeseBlauweKaart) &&
    f.blauwekaartbaan.any fun b => b.hogereKwalificaties && decide (b.minimum f.hadLaagBlauwekaartbedrag (f.loonpeildag.getD d) ≤ b.bedrag)

/-- Bij een loon op het minimum van 2026 maakt de aanvraagdatum verschil voor de vrijstelling.
De vergunningen en het werk worden beoordeeld op 1 januari 2027. -/
theorem loonpeildag_2026_of_2027 :
    let oud := Datum.nr ⟨2026, 12, 31⟩
    let nieuw := Datum.nr ⟨2027, 1, 1⟩
    let km : Verblijf := { status := .andere, vergunningen := [⟨.regulierBepaald .kennismigrant, nieuw, none⟩] }
    let bk : Verblijf := { status := .andere, vergunningen := [⟨.regulierBepaald .europeseBlauweKaart, nieuw, none⟩] }
    let k : Categoriefeiten := { kennismigrantloon := some ⟨29, 4357, false⟩, erkendEnMarktconform := true }
    let b : Categoriefeiten := { blauwekaartbaan := some ⟨true, 5942, false, false⟩ }
    art2_1_kennismigrant km nieuw { k with loonpeildag := some oud } = true ∧
    art2_1_kennismigrant km nieuw k = false ∧
    art2_2_blauweKaart bk nieuw { b with loonpeildag := some oud } = true ∧
    art2_2_blauweKaart bk nieuw b = false := by decide +kernel

/-- Art. 7.10 lid 1: de ministeriële regeling stelt deze vreemdeling vrij. Hij heeft de vergunning die bij de aanwijzing hoort. -/
@[artikel "7.10" 1, artikel "7.10" 2]
def art7_10_vrijgesteld (v : Verblijf) (d : Dag) (f : Categoriefeiten) : Bool :=
  match f.aangewezen7_10 with
  | some .houder => heeft v d (· == .regulierBepaald .andere)
  | some .gezinslid => heeft v d (· == .regulierBepaald .gezinslid)
  | none => false

vereist RegelingUitvoeringWav2022 voor art7_10_vrijgesteld omdat "bijlage I wijst de groepen aan"
vereist Vreemdelingenbesluit2000 art "3.4" lid 4 voor art7_10_vrijgesteld omdat "de vergunning onder een andere beperking"

end Wetgeving.BesluitUitvoeringWav2022
