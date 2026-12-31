import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verjaring
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.PachtAlgemeen

/-!
# Burgerlijk Wetboek Boek 7, titel 5: welke pachtregels niet gelden voor bepaald los land (art. 7:395–7:397)

Bron: BWBR0005290, toestand 9 december 2026, art. 7:395, 7:396 en 7:397.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Drie soorten pacht van los land vallen buiten een deel van titel 5: een klein perceel (7:395), teeltpacht (7:396) en geliberaliseerde
pacht (7:397). De namen "teeltpacht" en "geliberaliseerd" staan niet in de wet. `Loslandpacht` bevat de feiten, `Loslandpacht.regime` zegt
welke van de vier uitsluitingen op een dag gelden, en `Pachtregime.geldt` of een bepaling dan van toepassing is. Elke andere pachtregel die
een van de drie artikelen noemt, krijgt het regime als invoer. Gewone pacht is `Pachtregime.gewoon`.

**Lezingen.**
1. *Los land met een gebouw.* 7:395 tot en met 7:397 gelden voor "los land" en sluiten zelf 7:313 lid 2 uit. Een gebouw telt voor deze
   artikelen dus niet als los land, en een schuur zonder grond houdt alle bescherming. Andere lezing: 7:313 lid 2 maakt ook deze artikelen
   toepasselijk op gebouwen; dan heeft de uitsluiting van dat lid geen zin.
2. *Land en gebouwen in twee overeenkomsten (7:313 lid 3).* Lid 3 is niet uitgesloten. Zodra het geldt, zijn "de bepalingen omtrent
   verpachting van hoeven" van toepassing en is er geen los land meer in de zin van deze artikelen (`hoeveregels`). Andere lezing: de keuze
   van partijen voor 7:396 of 7:397 blijft gelden.
3. *Meer uitsluitingen tegelijk.* Een perceel van een halve hectare kan ook onder 7:396 of 7:397 vallen. De artikelen sluiten elkaar niet uit,
   dus een bepaling geldt alleen als geen van de drie haar uitsluit.
4. *7:396 lid 1, onder a tot en met d.* De onderdelen staan met "en" aan elkaar: alle vier zijn nodig.
5. *Registratie (7:396 lid 1 onder d).* Zolang niet is ingezonden, is niet voldaan aan lid 2 en geldt gewone pacht. Is op tijd ingezonden, dan
   geldt de uitsluiting vanaf die dag. Andere lezing: ook al in de twee maanden daarvoor.
6. *Onbepaalde tijd bij 7:397.* Lid 1 en 2 spreken van pacht "aangegaan voor een duur" van zes jaar of korter, of langer. Een overeenkomst zonder
   einddatum is voor geen van beide aangegaan. Andere lezing: onbepaald is langer dan zes jaar.
7. *Verlaging tot minder dan 50 are (7:395 lid 2).* Daartoe is de grondkamer niet bevoegd; zo'n besluit telt niet mee. Andere lezing: het geldt
   als een verlaging tot 50 are.
8. *Bekendmaking (7:395 lid 2 en 3).* Een besluit telt pas als het is goedgekeurd door de minister en in de Staatscourant heeft gestaan.
   Dat de bekendmaking een voorwaarde voor de werking is, staat er niet met zoveel woorden.

**Invoer.** Of partijen de uitsluiting "in de pachtovereenkomst hebben bepaald", of vruchtwisseling voor de teelt nodig is, of de inzending aan de
Uitvoeringswet grondkamers voldoet (die staat niet in Lean), de besluiten van de grondkamer, en de maatregel van bestuur van 7:397 lid 4.
Naar die maatregel is niet gezocht.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (maandenLater)

/-! ## Termijnen in deze titel -/

/-- De laatste dag van een wettelijke termijn van `maanden` maanden na dag `van`. Een termijn van ten hoogste drie maanden die op een zaterdag, zondag of
feestdag eindigt, loopt door tot en met de eerstvolgende werkdag (art. 1 en 4 Algemene termijnenwet). -/
def pachttermijnEinde (van : Dag) (maanden : Nat) : Dag :=
  if AlgemeneTermijnenwet.art4_a_uitgeslotenDuur (.maanden maanden) then termijnEindeMaanden van maanden
  else AlgemeneTermijnenwet.verschuif (termijnEindeMaanden van maanden)

/-- Is iets gedaan binnen `maanden` maanden na dag `van`? Niet vóór die dag, en uiterlijk op de laatste dag van de termijn. -/
def binnenPachtmaanden (van : Dag) (maanden : Nat) (gedaan : Dag) : Bool :=
  decide (van ≤ gedaan) && decide (gedaan ≤ pachttermijnEinde van maanden)

/-- **Eindigt een termijn van twee maanden op een zaterdag, dan is de maandag erna nog op tijd. Zes maanden worden niet verlengd. Na 28 februari
telt de hele laatste maand mee.** -/
theorem pachttermijnEinde_gevallen :
    pachttermijnEinde (Datum.nr ⟨2026, 9, 7⟩) 2 = Datum.nr ⟨2026, 11, 9⟩ ∧
    pachttermijnEinde (Datum.nr ⟨2026, 3, 7⟩) 6 = Datum.nr ⟨2026, 9, 7⟩ ∧
    pachttermijnEinde (Datum.nr ⟨2026, 2, 8⟩) 6 = Datum.nr ⟨2026, 8, 8⟩ ∧
    pachttermijnEinde (Datum.nr ⟨2025, 2, 28⟩) 2 = Datum.nr ⟨2025, 4, 30⟩ := by decide +kernel

/-- De eerste dag na een duur of periode van `maanden` maanden die ingaat op dag `ingang`; die dag telt zelf mee. Zo eindigt zes jaar vanaf 29 februari 2028 na 28 februari 2034, op 1 maart. -/
def eersteDagNaMaanden (ingang : Dag) (maanden : Nat) : Dag := termijnEindeMaanden (ingang - 1) maanden + 1

/-- **Een duur die op 29 februari ingaat, is net zo lang als een andere.** Drie maanden vanaf 30 november lopen tot 1 maart. -/
theorem eersteDagNaMaanden_gevallen :
    eersteDagNaMaanden (Datum.nr ⟨2026, 4, 1⟩) 72 = Datum.nr ⟨2032, 4, 1⟩ ∧ eersteDagNaMaanden (Datum.nr ⟨2028, 2, 29⟩) 72 = Datum.nr ⟨2034, 3, 1⟩ ∧
    eersteDagNaMaanden (Datum.nr ⟨2026, 11, 30⟩) 3 = Datum.nr ⟨2027, 3, 1⟩ := by decide +kernel

/-- De uiterste dag voor iets dat ten minste `maanden` maanden vóór dag `d` moet gebeuren: teruggerekend tot dezelfde datum, of de laatste dag van een kortere maand. De Algemene termijnenwet verschuift zo'n termijn niet (art. 1 lid 2 van die wet). -/
def maandenEerder (d : Dag) (maanden : Nat) : Dag :=
  let v := Kalender.datumVan d
  let n := v.jaar * 12 + v.maand - 1 - maanden
  (⟨n / 12, n % 12 + 1, min v.dag (Kalender.maandLengte (n / 12) (n % 12 + 1))⟩ : Datum).nr

/-- **Een maand voor 28 februari is 28 januari, niet 31 januari.** Een maand voor 31 maart is 28 februari, en een maand voor nieuwjaar valt in het oude jaar. -/
theorem maandenEerder_gevallen :
    maandenEerder (Datum.nr ⟨2026, 2, 28⟩) 1 = Datum.nr ⟨2026, 1, 28⟩ ∧ maandenEerder (Datum.nr ⟨2026, 3, 31⟩) 1 = Datum.nr ⟨2026, 2, 28⟩ ∧ maandenEerder (Datum.nr ⟨2032, 3, 31⟩) 1 = Datum.nr ⟨2032, 2, 29⟩ ∧ maandenEerder (Datum.nr ⟨2026, 1, 1⟩) 1 = Datum.nr ⟨2025, 12, 1⟩ ∧
    maandenEerder (Datum.nr ⟨2032, 3, 31⟩) 6 = Datum.nr ⟨2031, 9, 30⟩ := by decide +kernel

/-- Een machtiging van de grondkamer. Zij kan er "voorwaarden aan verbinden of daarbij een last opleggen" (art. 7:348 lid 4, 7:354 lid 5 en 7:396 lid 4). -/
@[artikel "7:348" 4, artikel "7:354" 5, artikel "7:396" 4]
inductive Pachtmachtiging where
  | geen
  /-- Verleend. `voorwaardenVervuld`: aan elke voorwaarde is voldaan, of er zijn er geen gesteld. -/
  | verleend (voorwaardenVervuld : Bool)
  deriving DecidableEq, Repr

/-- Kan er van de machtiging gebruik worden gemaakt? Niet zolang een voorwaarde niet is vervuld. Een last verandert daar niets aan. -/
@[artikel "7:348" 4, artikel "7:354" 5, artikel "7:396" 4]
def Pachtmachtiging.werkt : Pachtmachtiging → Bool
  | .geen => false
  | .verleend vervuld => vervuld

/-! ## De bepalingen die worden uitgesloten -/

/-- Een bepaling van titel 5. `letter` is de letter achter het nummer (`some 'a'` bij 7:399a). Zonder `lid` is het hele artikel bedoeld; bij een
artikel waarvan maar een deel is uitgesloten (7:313, 7:319, 7:348 en 7:399c), moet het lid erbij, en bij 7:319 lid 1 het onderdeel. -/
structure Pachtbepaling where
  artikel : Nat
  lid : Option Nat := none
  onderdeel : Option Char := none
  letter : Option Char := none
  deriving DecidableEq, Repr

/-- Een heel artikel zonder letter, tussen `van` en `tot en met`. -/
def Pachtbepaling.tussen (b : Pachtbepaling) (van tot : Nat) : Bool := b.letter.isNone && decide (van ≤ b.artikel) && decide (b.artikel ≤ tot)

/-- Art. 7:395 lid 1: "De artikelen 313 lid 2, 317–329, 332, 333, 348 leden 2–4, 350, 363, 364 en 366–384 zijn niet van toepassing". -/
@[artikel "7:395" 1]
def art7_395_lid1_uitgesloten (b : Pachtbepaling) : Bool :=
  (b.tussen 313 313 && b.lid == some 2) || b.tussen 317 329 || b.tussen 332 333 ||
  (b.tussen 348 348 && (b.lid == some 2 || b.lid == some 3 || b.lid == some 4)) ||
  b.tussen 350 350 || b.tussen 363 364 || b.tussen 366 384

/-- Art. 7:396 lid 1, aanhef: "De artikelen 313 lid 2, 318–325, 327, 328, 332, 333, 363, 364, 366–374 en 378–384 zijn niet van toepassing". -/
@[artikel "7:396" 1]
def art7_396_lid1_uitgesloten (b : Pachtbepaling) : Bool :=
  (b.tussen 313 313 && b.lid == some 2) || b.tussen 318 325 || b.tussen 327 328 || b.tussen 332 333 || b.tussen 363 364 ||
  b.tussen 366 374 || b.tussen 378 384

/-- De bepalingen die 7:397 lid 2 noemt, en die ook in lid 1 staan: "313 lid 2, 319 lid 1 onder c en d, 325, 363 tot en met 374 en 378 tot en met 384". -/
@[artikel "7:397" 2]
def art7_397_lid2_uitgesloten (b : Pachtbepaling) : Bool :=
  (b.tussen 313 313 && b.lid == some 2) || (b.tussen 319 319 && b.lid == some 1 && (b.onderdeel == some 'c' || b.onderdeel == some 'd')) ||
  b.tussen 325 325 || b.tussen 363 374 || b.tussen 378 384

/-- De bepalingen over de prijs die alleen lid 1 van 7:397 noemt en die een maatregel van bestuur volgens lid 4 weer van toepassing kan verklaren: "319 lid 1
onder a, 327, 328, 332, 333, 399a en 399c lid 1". -/
@[artikel "7:397" 1, artikel "7:397" 4]
def art7_397_lid4_prijsbepaling (b : Pachtbepaling) : Bool :=
  (b.tussen 319 319 && b.lid == some 1 && b.onderdeel == some 'a') || b.tussen 327 328 || b.tussen 332 333 ||
  (b.artikel == 399 && (b.letter == some 'a' || (b.letter == some 'c' && b.lid == some 1)))

/-- Art. 7:397 lid 1: niet van toepassing zijn de bepalingen van lid 2 en de prijsbepalingen, tenzij een maatregel van bestuur die laatste volgens lid 4 toch van
toepassing verklaart (`maatregel`). -/
@[artikel "7:397" 1, artikel "7:397" 4]
def art7_397_lid1_uitgesloten (maatregel : Bool) (b : Pachtbepaling) : Bool :=
  art7_397_lid2_uitgesloten b || (art7_397_lid4_prijsbepaling b && !maatregel)

/-- Welke uitsluitingen op een pachtovereenkomst van toepassing zijn. -/
@[artikel "7:395", artikel "7:396", artikel "7:397"]
structure Pachtregime where
  /-- Art. 7:395: los land dat niet groter is dan een hectare. -/
  klein : Bool := false
  /-- Art. 7:396: een- of tweejarige teelt met vruchtwisseling, geregistreerd. -/
  teelt : Bool := false
  /-- Art. 7:397 lid 1: zes jaar of korter. -/
  hoogstensZes : Bool := false
  /-- Art. 7:397 lid 2: langer dan zes jaar. -/
  langerDanZes : Bool := false
  /-- Art. 7:397 lid 4: de maatregel van bestuur geldt. -/
  maatregel : Bool := false
  deriving DecidableEq, Repr

/-- Gewone pacht: niets is uitgesloten. -/
def Pachtregime.gewoon : Pachtregime := {}

/-- Geldt deze bepaling, of sluit een van de drie artikelen haar uit (lezing 3)? -/
@[artikel "7:395" 1, artikel "7:396" 1, artikel "7:397" 1, artikel "7:397" 2]
def Pachtregime.geldt (r : Pachtregime) (b : Pachtbepaling) : Bool :=
  !((r.klein && art7_395_lid1_uitgesloten b) || (r.teelt && art7_396_lid1_uitgesloten b) ||
    (r.hoogstensZes && art7_397_lid1_uitgesloten r.maatregel b) || (r.langerDanZes && art7_397_lid2_uitgesloten b))

/-! ## De oppervlakte (art. 7:395) -/

/-- Een andere overeenkomst waarmee iemand land in gebruik geeft, "in welke vorm en onder welke benaming ook" (art. 7:395 lid 4). -/
@[artikel "7:395" 4]
structure LandInGebruik where
  /-- In vierkante meters. -/
  oppervlakte : Nat
  losLand : Bool := true
  voorLandbouw : Bool := true
  tegenprestatie : Bool := true
  /-- Van dezelfde partij aan dezelfde partij. Personen die samen in een samenwerkingsverband een landbouwbedrijf uitoefenen, tellen als één partij. -/
  zelfdePartijen : Bool := true
  /-- Tweede zin: het moet worden aangenomen dat zij niet, of voor een andere oppervlakte, zou zijn gesloten zonder de oppervlaktegrens. -/
  omDeGrens : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:395 lid 4: telt deze overeenkomst met de pachtovereenkomst mee als één overeenkomst? -/
@[artikel "7:395" 4]
def LandInGebruik.teltMee (i : LandInGebruik) : Bool :=
  (i.losLand && i.voorLandbouw && i.tegenprestatie && i.zelfdePartijen) || i.omDeGrens

/-- Een besluit van de grondkamer dat de oppervlakte van een hectare verlaagt (art. 7:395 lid 2 en 3). -/
@[artikel "7:395" 2, artikel "7:395" 3]
structure Oppervlaktebesluit where
  /-- De verlaagde oppervlakte in vierkante meters. -/
  oppervlakte : Nat
  /-- "voor een bepaalde tak van bodemcultuur" -/
  tak : Art7_312_Tak
  /-- Het land ligt in het ressort, of in het gedeelte waarvoor het besluit geldt. -/
  landInGebied : Bool := true
  /-- Lid 3: goedgekeurd door de minister. -/
  goedgekeurd : Bool := true
  /-- Lid 2: bekendgemaakt in de Staatscourant. -/
  inStaatscourant : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:395 lid 2 en 3: geldt het besluit voor land dat voor deze tak wordt gebruikt? Het moet verlagen, "doch niet tot minder dan 50 are" (lezing 7). -/
@[artikel "7:395" 2, artikel "7:395" 3]
def Oppervlaktebesluit.geldt (o : Oppervlaktebesluit) (tak : Art7_312_Tak) : Bool :=
  o.tak == tak && o.landInGebied && o.goedgekeurd && o.inStaatscourant && decide (5000 ≤ o.oppervlakte) && decide (o.oppervlakte < 10000)

/-- Art. 7:395 lid 1 en 2: de oppervlakte in vierkante meters tot en met welke los land "niet groter" is: een hectare, of minder na een besluit. -/
@[artikel "7:395" 1, artikel "7:395" 2]
def art7_395_grens (besluit : Option Oppervlaktebesluit) (tak : Art7_312_Tak) : Nat :=
  match besluit with
  | some o => if o.geldt tak then o.oppervlakte else 10000
  | none => 10000

/-- Art. 7:395 lid 1 en 4: de oppervlakte die telt: die van de pachtovereenkomst en van elke overeenkomst die met haar als één geldt. -/
@[artikel "7:395" 4]
def art7_395_lid4_oppervlakte (eigen : Nat) (andere : List LandInGebruik) : Nat :=
  eigen + ((andere.filter (·.teltMee)).map (·.oppervlakte)).foldl (· + ·) 0

/-! ## De feiten, en de uitsluiting die daaruit volgt (art. 7:395 tot en met 7:397) -/

/-- Voor welke teelt de overeenkomst is aangegaan (art. 7:396 lid 1 onder b). -/
@[artikel "7:396" 1]
inductive Teeltduur where
  | eenjarig
  | tweejarig
  /-- Een teelt van meer jaren, zoals fruitbomen. -/
  | meerjarig
  deriving DecidableEq, Repr

/-- Art. 7:396 lid 1 onder b: "één- of tweejarige teelten voor de duur van ten hoogste één onderscheidenlijk twee jaar", in jaren. -/
@[artikel "7:396" 1]
def Teeltduur.hoogsteJaren : Teeltduur → Option Nat
  | .eenjarig => some 1
  | .tweejarig => some 2
  | .meerjarig => none

/-- De inzending ter registratie (art. 7:396 lid 2 en 3). -/
@[artikel "7:396" 2, artikel "7:396" 3]
structure Registratie where
  ingezonden : Dag
  /-- Lid 2: door een van de partijen. -/
  doorPartij : Bool := true
  /-- Lid 3: met de formaliteiten van de Uitvoeringswet grondkamers voor een verzoek tot goedkeuring. -/
  formaliteiten : Bool := true
  /-- Lid 3: bij de grondkamer die voor zo'n verzoek bevoegd is. -/
  bevoegdeGrondkamer : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:396 lid 2 en 3: is de overeenkomst, gesloten op `aangegaan`, goed en binnen twee maanden ter registratie ingezonden? De mededeling van de registratie
door de secretaris is geen voorwaarde. -/
@[artikel "7:396" 2, artikel "7:396" 3]
def Registratie.voldoet (g : Registratie) (aangegaan : Dag) : Bool :=
  binnenPachtmaanden aangegaan 2 g.ingezonden && g.doorPartij && g.formaliteiten && g.bevoegdeGrondkamer

/-- De feiten over een pachtovereenkomst waarop 7:395 tot en met 7:397 kunnen slaan. -/
structure Loslandpacht where
  goed : Pachtgoed := { land := true, landbouw := true }
  /-- Art. 7:313 lid 3: naast deze overeenkomst is er een over gebouwen, zodat de bepalingen over hoeven gelden (lezing 2). -/
  hoeveregels : Bool := false
  /-- In vierkante meters. -/
  oppervlakte : Nat
  andere : List LandInGebruik := []
  tak : Art7_312_Tak := .akkerbouw
  besluit : Option Oppervlaktebesluit := none
  aangegaan : Dag
  ingang : Dag
  /-- De eerste dag na de duur waarvoor zij is aangegaan. `none`: voor onbepaalde tijd. -/
  eersteDagNa : Option Dag
  /-- Art. 7:396 lid 1 onder a: partijen hebben in de overeenkomst bepaald dat zij onder 7:396 valt. -/
  bepaald396 : Bool := false
  /-- Art. 7:397 lid 1 en 2 onder a: partijen hebben in de overeenkomst bepaald dat zij onder 7:397 valt. -/
  bepaald397 : Bool := false
  teelt : Teeltduur := .meerjarig
  vruchtwisselingNodig : Bool := false
  registratie : Option Registratie := none
  deriving DecidableEq, Repr

/-- Gaat het om los land in de zin van deze artikelen (lezing 1 en 2)? -/
@[artikel "7:395" 1, artikel "7:396" 1, artikel "7:397" 1, artikel "7:397" 2]
def Loslandpacht.isLosLand (l : Loslandpacht) : Bool := l.goed.losLand && !l.hoeveregels

/-- Is de overeenkomst aangegaan voor ten hoogste zoveel jaar? `none`: zij heeft geen einddatum. De termijn loopt vanaf de ingangsdag, die zelf meetelt. -/
def Loslandpacht.hoogstensJaren (l : Loslandpacht) (jaren : Nat) : Option Bool :=
  l.eersteDagNa.map fun e => decide (e ≤ eersteDagNaMaanden l.ingang (12 * jaren))

/-- Art. 7:395 lid 1, 2 en 4: los land dat niet groter is dan de grens. -/
@[artikel "7:395" 1]
def art7_395_klein (l : Loslandpacht) : Bool :=
  l.isLosLand && decide (art7_395_lid4_oppervlakte l.oppervlakte l.andere ≤ art7_395_grens l.besluit l.tak)

/-- Art. 7:396 lid 1 onder a, b en c: los land, met de afspraak, voor een korte teelt en met nodige vruchtwisseling. -/
@[artikel "7:396" 1]
def art7_396_lid1_abc (l : Loslandpacht) : Bool :=
  l.isLosLand && l.bepaald396 && (l.teelt.hoogsteJaren.any fun n => l.hoogstensJaren n == some true) && l.vruchtwisselingNodig

/-- Art. 7:396 lid 1 onder a tot en met d: alle vier de voorwaarden, op dag `op` (lezing 4 en 5). -/
@[artikel "7:396" 1]
def art7_396_lid1_teelt (l : Loslandpacht) (op : Dag) : Bool :=
  art7_396_lid1_abc l && l.registratie.any fun g => g.voldoet l.aangegaan && decide (g.ingezonden ≤ op)

/-- Art. 7:397 lid 1: partijen hebben het bepaald en de duur is zes jaar of korter. -/
@[artikel "7:397" 1]
def art7_397_lid1_hoogstensZes (l : Loslandpacht) : Bool := l.isLosLand && l.bepaald397 && l.hoogstensJaren 6 == some true

/-- Art. 7:397 lid 2: partijen hebben het bepaald en de duur is langer dan zes jaar. -/
@[artikel "7:397" 2]
def art7_397_lid2_langerDanZes (l : Loslandpacht) : Bool := l.isLosLand && l.bepaald397 && l.hoogstensJaren 6 == some false

/-- Een maatregel van bestuur die de prijsbepalingen toch laat gelden (art. 7:397 lid 4). -/
@[artikel "7:397" 4]
structure Prijsmaatregel where
  /-- De datum van uitgifte van het Staatsblad waarin hij is geplaatst. -/
  staatsblad : Dag
  /-- De dag van inwerkingtreding die hij zelf noemt. -/
  inwerking : Dag
  deriving DecidableEq, Repr

/-- Art. 7:397 lid 4: geldt de maatregel op dag `op`? Hij "treedt niet eerder in werking dan acht weken na de datum van uitgifte van het Staatsblad". Dat
van de plaatsing onverwijld mededeling wordt gedaan aan beide kamers, is een plicht en geen voorwaarde. -/
@[artikel "7:397" 4]
def Prijsmaatregel.geldtOp (m : Prijsmaatregel) (op : Dag) : Bool := decide (max m.inwerking (m.staatsblad + 7 * 8) ≤ op)

/-- De uitsluitingen die op dag `op` gelden. -/
@[artikel "7:395" 1, artikel "7:396" 1, artikel "7:397"]
def Loslandpacht.regime (l : Loslandpacht) (op : Dag) (m : Option Prijsmaatregel := none) : Pachtregime :=
  { klein := art7_395_klein l, teelt := art7_396_lid1_teelt l op, hoogstensZes := art7_397_lid1_hoogstensZes l
    langerDanZes := art7_397_lid2_langerDanZes l, maatregel := m.any (·.geldtOp op) }

/-- Art. 7:397 lid 3: de grondkamer wijzigt de overeenkomst (7:320) alleen als zij daarna nog een overeenkomst is "als bedoeld in dit artikel". `na` is de
overeenkomst na de wijziging. Buiten 7:397 beperkt dit lid niets. -/
@[artikel "7:397" 3]
def art7_397_lid3_magWijzigen (voor na : Loslandpacht) : Bool :=
  !(art7_397_lid1_hoogstensZes voor || art7_397_lid2_langerDanZes voor) || art7_397_lid1_hoogstensZes na || art7_397_lid2_langerDanZes na

/-! ## Onderverpachting voor een teelt (art. 7:396 lid 4) -/

/-- Art. 7:396 lid 4: mag de grondkamer de pachter machtigen tot onderverpachting voor een teelt? De verpachter weigerde de toestemming van 7:355, de
gewenste onderverpachting voldoet aan lid 1 onder a, b en c (`onder`), zij dient het algemeen landbouwbelang en geen redelijk belang van de verpachter verzet zich. De
grondkamer "verleent" haar dan. De registratie (onder d) volgt pas als de onderverpachting is gesloten. -/
@[artikel "7:396" 4]
def art7_396_lid4_machtiging (toestemmingGeweigerd gevraagd : Bool) (onder : Loslandpacht) (dientLandbouw redelijkBelangVerzet : Bool) : Bool :=
  toestemmingGeweigerd && gevraagd && art7_396_lid1_abc onder && dientLandbouw && !redelijkBelangVerzet

/-- Art. 7:396 lid 4, slot: de tegenprestatie die de pachter na de machtiging aan zijn verpachter betaalt. Op verzoek van de verpachter kan de grondkamer haar
herzien (`herzien`), ook boven de grens van 7:327 lid 1, als de prijs van de onderverpachting daartoe aanleiding geeft. -/
@[artikel "7:396" 4]
def art7_396_lid4_tegenprestatie (machtiging verzoekVerpachter aanleiding : Bool) (oud : Nat) (herzien : Option Nat) : Nat :=
  if machtiging && verzoekVerpachter && aanleiding then herzien.getD oud else oud

/-! ## Stellingen -/

/-- Een akker van twee hectare, op 1 maart 2026 gesloten voor precies zes jaar, met de keuze voor 7:397. -/
def akkerZesJaar : Loslandpacht :=
  { oppervlakte := 20000, aangegaan := Datum.nr ⟨2026, 3, 1⟩, ingang := Datum.nr ⟨2026, 4, 1⟩, eersteDagNa := some (Datum.nr ⟨2032, 4, 1⟩), bepaald397 := true }

/-- Een perceel van twee hectare voor bieten in 2026, op tijd geregistreerd. -/
def bietenland : Loslandpacht :=
  { oppervlakte := 20000, aangegaan := Datum.nr ⟨2026, 3, 2⟩, ingang := Datum.nr ⟨2026, 4, 1⟩, eersteDagNa := some (Datum.nr ⟨2027, 4, 1⟩), bepaald396 := true
    teelt := .eenjarig, vruchtwisselingNodig := true, registratie := some { ingezonden := Datum.nr ⟨2026, 4, 15⟩ } }

/-- **Bij gewone pacht geldt elke bepaling van de titel.** -/
theorem Pachtregime.gewoon_geldt (b : Pachtbepaling) : Pachtregime.gewoon.geldt b = true := rfl

/-- **Voor een gebouw maakt geen van de drie artikelen een uitzondering, hoe klein het ook is en wat partijen ook afspreken.** Zo blijft 7:313 lid 2 buiten beeld. -/
theorem art7_395_397_gebouw (l : Loslandpacht) (op : Dag) (m : Option Prijsmaatregel) (b : Pachtbepaling) (h : art7_313_lid2_gebouwGeldtAlsLosLand l.goed = true) :
    (l.regime op m).geldt b = true := by
  have hg : l.goed.gebouwen = true := by simp only [art7_313_lid2_gebouwGeldtAlsLosLand, Bool.and_eq_true] at h; exact h.1
  have hl : l.isLosLand = false := by simp [Loslandpacht.isLosLand, Pachtgoed.losLand, hg]
  simp [Loslandpacht.regime, art7_395_klein, art7_396_lid1_teelt, art7_396_lid1_abc, art7_397_lid1_hoogstensZes, art7_397_lid2_langerDanZes, hl, Pachtregime.geldt]

/-- **Een hectare is klein, een vierkante meter meer niet.** Een tweede perceel van dezelfde verpachter telt mee, ook als het huur heet, en een perceel dat om de
grens op naam van een ander staat ook. Zonder tegenprestatie of voor iets anders dan landbouw telt het niet mee. -/
theorem art7_395_lid1_lid4_hectare :
    let l (n : Nat) (a : List LandInGebruik) : Loslandpacht := { oppervlakte := n, andere := a, aangegaan := 0, ingang := 1, eersteDagNa := none }
    art7_395_klein (l 10000 []) = true ∧ art7_395_klein (l 10001 []) = false ∧
    art7_395_klein (l 6000 [{ oppervlakte := 4001 }]) = false ∧ art7_395_klein (l 6000 [{ oppervlakte := 4000 }]) = true ∧
    art7_395_klein (l 6000 [{ oppervlakte := 3000 }, { oppervlakte := 3000 }]) = false ∧
    art7_395_klein (l 6000 [{ oppervlakte := 9000, zelfdePartijen := false }]) = true ∧
    art7_395_klein (l 6000 [{ oppervlakte := 9000, zelfdePartijen := false, omDeGrens := true }]) = false ∧
    art7_395_klein (l 6000 [{ oppervlakte := 9000, tegenprestatie := false }]) = true ∧
    art7_395_klein (l 6000 [{ oppervlakte := 9000, voorLandbouw := false }]) = true ∧
    art7_395_klein (l 6000 [{ oppervlakte := 9000, losLand := false }]) = true := by decide

/-- **De grondkamer kan de grens voor een tak verlagen tot 50 are, maar niet verder en niet verhogen.** Voor een andere tak, buiten het gebied, zonder goedkeuring of
zonder bekendmaking blijft het een hectare. -/
theorem art7_395_lid2_lid3_besluit :
    let o : Oppervlaktebesluit := { oppervlakte := 5000, tak := .tuinbouw }
    art7_395_grens (some o) .tuinbouw = 5000 ∧ art7_395_grens (some o) .akkerbouw = 10000 ∧
    art7_395_grens (some { o with oppervlakte := 4999 }) .tuinbouw = 10000 ∧ art7_395_grens (some { o with oppervlakte := 15000 }) .tuinbouw = 10000 ∧
    art7_395_grens (some { o with oppervlakte := 9999 }) .tuinbouw = 9999 ∧
    art7_395_grens (some { o with landInGebied := false }) .tuinbouw = 10000 ∧ art7_395_grens (some { o with goedgekeurd := false }) .tuinbouw = 10000 ∧
    art7_395_grens (some { o with inStaatscourant := false }) .tuinbouw = 10000 ∧
    art7_395_klein { oppervlakte := 6000, tak := .tuinbouw, besluit := some o, aangegaan := 0, ingang := 1, eersteDagNa := none } = false := by decide

/-- **Voor een- en tweejarige teelt gelden alle vier de voorwaarden samen.** Zonder afspraak, zonder nodige vruchtwisseling, voor een meerjarige teelt, een dag te lang
of zonder registratie is het gewone pacht. Een tweejarige teelt mag twee jaar duren, een eenjarige niet. -/
theorem art7_396_lid1_alleVier :
    let op := Datum.nr ⟨2026, 6, 1⟩
    art7_396_lid1_teelt bietenland op = true ∧ art7_396_lid1_teelt { bietenland with bepaald396 := false } op = false ∧
    art7_396_lid1_teelt { bietenland with vruchtwisselingNodig := false } op = false ∧ art7_396_lid1_teelt { bietenland with teelt := .meerjarig } op = false ∧
    art7_396_lid1_teelt { bietenland with registratie := none } op = false ∧
    art7_396_lid1_teelt { bietenland with eersteDagNa := some (Datum.nr ⟨2027, 4, 2⟩) } op = false ∧
    art7_396_lid1_teelt { bietenland with eersteDagNa := some (Datum.nr ⟨2028, 4, 1⟩) } op = false ∧
    art7_396_lid1_teelt { bietenland with eersteDagNa := some (Datum.nr ⟨2028, 4, 1⟩), teelt := .tweejarig } op = true ∧
    art7_396_lid1_teelt { bietenland with eersteDagNa := some (Datum.nr ⟨2028, 4, 2⟩), teelt := .tweejarig } op = false ∧
    art7_396_lid1_teelt { bietenland with eersteDagNa := none } op = false ∧
    art7_396_lid1_teelt bietenland (Datum.nr ⟨2026, 4, 14⟩) = false := by decide +kernel

/-- **De registratie moet binnen twee maanden.** De twee maanden na 2 maart 2026 eindigen op een zaterdag, dus maandag 4 mei is op tijd en dinsdag niet. Een
inzending door een ander, zonder de formaliteiten of bij een andere grondkamer telt niet. -/
theorem art7_396_lid3_tweeMaanden :
    let aan := Datum.nr ⟨2026, 3, 2⟩
    let g (d : Datum) : Registratie := { ingezonden := d.nr }
    (g ⟨2026, 5, 4⟩).voldoet aan = true ∧ (g ⟨2026, 5, 5⟩).voldoet aan = false ∧ (g ⟨2026, 3, 1⟩).voldoet aan = false ∧
    ({ g ⟨2026, 4, 1⟩ with doorPartij := false } : Registratie).voldoet aan = false ∧
    ({ g ⟨2026, 4, 1⟩ with formaliteiten := false } : Registratie).voldoet aan = false ∧
    ({ g ⟨2026, 4, 1⟩ with bevoegdeGrondkamer := false } : Registratie).voldoet aan = false := by decide +kernel

/-- **Precies zes jaar valt onder lid 1 van 7:397, een dag langer onder lid 2.** Zonder de afspraak, voor onbepaalde tijd of met de regels voor hoeven geldt geen van beide.
Een pacht die op 29 februari ingaat, duurt zes jaar tot 1 maart. -/
theorem art7_397_zesJaar :
    let langer := { akkerZesJaar with eersteDagNa := some (Datum.nr ⟨2032, 4, 2⟩) }
    art7_397_lid1_hoogstensZes akkerZesJaar = true ∧ art7_397_lid2_langerDanZes akkerZesJaar = false ∧
    art7_397_lid1_hoogstensZes langer = false ∧ art7_397_lid2_langerDanZes langer = true ∧
    (∀ l ∈ [{ akkerZesJaar with bepaald397 := false }, { akkerZesJaar with eersteDagNa := none }, { akkerZesJaar with hoeveregels := true }, { langer with bepaald397 := false }],
      art7_397_lid1_hoogstensZes l = false ∧ art7_397_lid2_langerDanZes l = false) ∧
    art7_397_lid1_hoogstensZes { akkerZesJaar with ingang := Datum.nr ⟨2028, 2, 29⟩, eersteDagNa := some (Datum.nr ⟨2034, 3, 1⟩) } = true ∧
    art7_397_lid2_langerDanZes { akkerZesJaar with ingang := Datum.nr ⟨2028, 2, 29⟩, eersteDagNa := some (Datum.nr ⟨2034, 3, 2⟩) } = true := by decide +kernel

/-- De artikelnummers van titel 5 waarvan `u` het hele artikel uitsluit. -/
def geheelUitgesloten (u : Pachtbepaling → Bool) : List Nat := (List.range' 311 89).filter fun n => u { artikel := n }

/-- **De opsommingen van 7:395 lid 1, 7:396 lid 1 en 7:397 lid 1 en 2, voluit.** 7:395 laat bijvoorbeeld 7:330, 7:331 en 7:365 gelden, 7:396 ook 7:317, 7:326, 7:329, 7:350, 7:365
en 7:375–7:377, en 7:397 de goedkeuring van 7:318. -/
theorem art7_395_396_397_artikelen :
    geheelUitgesloten art7_395_lid1_uitgesloten = [317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 332, 333, 350, 363, 364, 366, 367, 368, 369, 370,
      371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384] ∧
    geheelUitgesloten art7_396_lid1_uitgesloten = [318, 319, 320, 321, 322, 323, 324, 325, 327, 328, 332, 333, 363, 364, 366, 367, 368, 369, 370, 371, 372, 373, 374, 378,
      379, 380, 381, 382, 383, 384] ∧
    geheelUitgesloten (art7_397_lid1_uitgesloten false) = [325, 327, 328, 332, 333, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 378, 379, 380, 381, 382,
      383, 384] ∧
    geheelUitgesloten art7_397_lid2_uitgesloten = [325, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 378, 379, 380, 381, 382, 383, 384] ∧
    geheelUitgesloten (art7_397_lid1_uitgesloten true) = geheelUitgesloten art7_397_lid2_uitgesloten := by decide

/-- **De leden en onderdelen die apart zijn uitgesloten.** De artikelen ernaast (7:314, 7:320 en 7:349) doen daar niet aan mee. 7:313 lid 2 bij alle vier; 7:348 lid 2 tot en met 4, maar niet lid 1, alleen bij 7:395; 7:319 lid 1 onder c en d bij
beide leden van 7:397, onder a alleen bij lid 1 en alleen zolang geen maatregel van bestuur anders zegt; en 7:399a en 7:399c lid 1 net zo. -/
theorem art7_395_396_397_leden :
    let lid (a n : Nat) : Pachtbepaling := { artikel := a, lid := some n }
    let o (c : Char) : Pachtbepaling := { artikel := 319, lid := some 1, onderdeel := some c }
    (∀ u ∈ [art7_395_lid1_uitgesloten, art7_396_lid1_uitgesloten, art7_397_lid1_uitgesloten true, art7_397_lid2_uitgesloten],
      u (lid 314 2) = false ∧ u { artikel := 320, lid := some 1, onderdeel := some 'c' } = u { artikel := 320 } ∧ u { artikel := 320, lid := some 1, onderdeel := some 'a' } = u { artikel := 320 } ∧ u (lid 313 2) = true ∧ u (lid 313 1) = false ∧ u (lid 313 3) = false ∧ u (lid 313 4) = false ∧ u { artikel := 399, letter := some 'a' } = false) ∧
    [1, 2, 3, 4].map (fun n => art7_395_lid1_uitgesloten (lid 348 n)) = [false, true, true, true] ∧ (∀ n ∈ [1, 2], art7_395_lid1_uitgesloten (lid 349 n) = false) ∧ art7_397_lid1_uitgesloten false { artikel := 320, lid := some 1, onderdeel := some 'a' } = false ∧
    (∀ n ∈ [1, 2, 3, 4], art7_396_lid1_uitgesloten (lid 348 n) = false ∧ art7_397_lid1_uitgesloten false (lid 348 n) = false) ∧
    ['a', 'b', 'c', 'd', 'e', 'f'].map (fun c => art7_397_lid1_uitgesloten false (o c)) = [true, false, true, true, false, false] ∧
    ['a', 'b', 'c', 'd', 'e', 'f'].map (fun c => art7_397_lid1_uitgesloten true (o c)) = [false, false, true, true, false, false] ∧
    ['a', 'b', 'c', 'd', 'e', 'f'].map (fun c => art7_397_lid2_uitgesloten (o c)) = [false, false, true, true, false, false] ∧
    art7_397_lid1_uitgesloten false { artikel := 399, letter := some 'a' } = true ∧
    [1, 2, 3].map (fun n => art7_397_lid1_uitgesloten false { artikel := 399, letter := some 'c', lid := some n }) = [true, false, false] ∧
    (∀ c ∈ ['b', 'd', 'e'], art7_397_lid1_uitgesloten false { artikel := 399, letter := some c } = false) ∧
    art7_397_lid1_uitgesloten true { artikel := 399, letter := some 'c', lid := some 1 } = false := by decide

/-- **Een maatregel van bestuur laat de prijsregels weer gelden, maar niet binnen acht weken na het Staatsblad.** Een pacht voor langer dan zes jaar had die regels al. -/
theorem art7_397_lid4_achtWeken :
    let m : Prijsmaatregel := { staatsblad := Datum.nr ⟨2027, 1, 4⟩, inwerking := Datum.nr ⟨2027, 2, 1⟩ }
    let prijs : Pachtbepaling := { artikel := 327 }
    m.geldtOp (Datum.nr ⟨2027, 2, 28⟩) = false ∧ m.geldtOp (Datum.nr ⟨2027, 3, 1⟩) = true ∧
    ({ m with inwerking := Datum.nr ⟨2027, 4, 1⟩ } : Prijsmaatregel).geldtOp (Datum.nr ⟨2027, 3, 31⟩) = false ∧
    (akkerZesJaar.regime (Datum.nr ⟨2027, 2, 28⟩) (some m)).geldt prijs = false ∧ (akkerZesJaar.regime (Datum.nr ⟨2027, 3, 1⟩) (some m)).geldt prijs = true ∧
    (akkerZesJaar.regime (Datum.nr ⟨2027, 3, 1⟩) (some m)).geldt { artikel := 325 } = false ∧
    ({ akkerZesJaar with eersteDagNa := some (Datum.nr ⟨2033, 4, 1⟩) }.regime (Datum.nr ⟨2027, 2, 28⟩)).geldt prijs = true := by decide +kernel

/-- **De grondkamer mag een overeenkomst onder 7:397 niet zo wijzigen dat zij gewone pacht wordt.** Verlengen tot tien jaar mag wel, want dan geldt lid 2. Gewone pacht mag zij gewoon wijzigen. -/
theorem art7_397_lid3_blijft :
    art7_397_lid3_magWijzigen akkerZesJaar { akkerZesJaar with bepaald397 := false } = false ∧
    art7_397_lid3_magWijzigen akkerZesJaar { akkerZesJaar with eersteDagNa := some (Datum.nr ⟨2036, 4, 1⟩) } = true ∧
    art7_397_lid3_magWijzigen { akkerZesJaar with bepaald397 := false } { akkerZesJaar with bepaald397 := false } = true ∧
    (∀ voor na : Loslandpacht, (art7_397_lid1_hoogstensZes voor || art7_397_lid2_langerDanZes voor) = true → na.bepaald397 = false →
      art7_397_lid3_magWijzigen voor na = false) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun voor na h hn => ?_⟩
  have a : art7_397_lid1_hoogstensZes na = false := by simp [art7_397_lid1_hoogstensZes, hn]
  have b : art7_397_lid2_langerDanZes na = false := by simp [art7_397_lid2_langerDanZes, hn]
  simp only [art7_397_lid3_magWijzigen, h, a, b]; rfl

/-- **Weigert de verpachter, dan kan de grondkamer onderverpachting voor een teelt toestaan als dat het landbouwbelang dient en de verpachter er geen redelijk belang tegen heeft.** Registreren
hoeft dan nog niet. Is het geen wisselbouw of is geen toestemming geweigerd, dan kan het niet. Alleen op verzoek van de verpachter kan zijn eigen pachtprijs omhoog, ook boven de gewone grens. -/
theorem art7_396_lid4_onderverpachten :
    art7_396_lid4_machtiging true true bietenland true false = true ∧ art7_396_lid4_machtiging true true bietenland true true = false ∧
    art7_396_lid4_machtiging true true bietenland false false = false ∧ art7_396_lid4_machtiging false true bietenland true false = false ∧
    art7_396_lid4_machtiging true false bietenland true false = false ∧
    art7_396_lid4_machtiging true true { bietenland with registratie := none } true false = true ∧ art7_396_lid4_machtiging true true { bietenland with vruchtwisselingNodig := false } true false = false ∧
    art7_396_lid4_tegenprestatie true true true 800 (some 1200) = 1200 ∧ art7_396_lid4_tegenprestatie true false true 800 (some 1200) = 800 ∧
    art7_396_lid4_tegenprestatie true true false 800 (some 1200) = 800 ∧ art7_396_lid4_tegenprestatie false true true 800 (some 1200) = 800 ∧
    art7_396_lid4_tegenprestatie true true true 800 none = 800 := by decide +kernel

end Wetgeving.BurgerlijkWetboek
