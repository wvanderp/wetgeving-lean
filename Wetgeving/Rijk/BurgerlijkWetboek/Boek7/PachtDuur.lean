import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.GevolgenOvereenkomst
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.PachtGoedkeuring

/-!
# Burgerlijk Wetboek Boek 7, titel 5: duur van de pachtovereenkomst (art. 7:325–7:326)

Bron: BWBR0005290, toestand 9 december 2026 (`boek7.xml` in de bron-map, inwerkingtreding 9 december 2026),
art. 7:325 en 7:326. <https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Dit bestand bevat: de wettelijke duur van twaalf jaar voor een hoeve en zes jaar voor los land (7:325 lid 1), de langere en
de kortere duur (lid 2 en 3), de eisen aan een goedkeuring van een kortere duur (lid 4), de verlenging van rechtswege (lid 5),
de verlenging door de rechter na een kortere goedgekeurde termijn (lid 6 en 7), de herziening aan het eind van een termijn
(7:326), en de ingang bij goedkeuring (7:322 lid 1 en 2, die naar 7:325 verwijzen).

Gebruikt: 7:313 (hoeve en los land, `PachtAlgemeen.lean`), 7:322 (`PachtGoedkeuring.lean`), 6:258 (`Boek6/GevolgenOvereenkomst.lean`)
en de datumhulp `maandenLater` (`Basis/Kalender.lean`).

**Los land.** Art. 7:395 tot en met 7:397 sluiten 7:325 uit voor bepaalde pacht van los land, en 7:395 ook 7:326 (`PachtLosLand.lean`). Elke regel met een
rechtsgevolg krijgt daarom het `Pachtregime` als invoer. Zonder 7:325 is er geen wettelijke duur, geen eis aan een kortere of langere duur en geen verlenging van
rechtswege of door de rechter. Definities die alleen een dag uitrekenen of een feit beschrijven, hebben geen regime.

**Rekenwijze.** Duren zijn in maanden, twaalf per jaar. Een duur met een deel van een maand past
niet in het model. Een einddatum is de eerste dag ná de termijn: de volgende termijn begint
op die dag (lezing 1).

**Lezingen.** Elke keuze die de tekst open laat, staat hier met de andere lezing erbij. Nummers 4, 7, 8 en 9 zijn twijfelgevallen.

1. *Einddatum (7:325 lid 1, 7:326 lid 1 en lid 3).* De tekst zegt niet of de einddatum de laatste dag van de termijn is of de dag
   erna. Wij nemen de dag erna. Dan begint de volgende termijn op die dag, en een verzoek is tijdig op een dag vóór die dag
   (7:326 lid 1, "voor het verstrijken"). Andere lezing: de laatste dag zelf; dan schuift elke einddatum één dag op.
2. *Ingang van de duur (7:325 lid 1).* De tekst zegt niet vanaf wanneer de duur loopt. Dat is invoer, behalve als niet op
   tijd is ingezonden en de goedkeuring toch komt (7:322 lid 1): dan gaat de duur in bij de aanvang van het pachtjaar dat volgt op het pachtjaar waarin is ingezonden
   (`art7_322_lid1_ingangDuur`). Volgens 7:322 lid 2 kan de grondkamer een eerder tijdstip bepalen; dat is ook invoer.
   De duur kan dus al vóór de goedkeuring zijn ingegaan.
3. *Pachtjaar.* Het begrip "pachtjaar" is in `boek7.xml` niet gedefinieerd. Het komt voor in 7:322 lid 1 en elders in Boek 7
   (o.a. 7:330 t/m 7:332). Wij nemen de aanvang van elk pachtjaar als invoer (`aanvang : Nat → Dag`, per jaar) en het nummer van
   het pachtjaar waarin is ingezonden. De voorbeelden zetten elk pachtjaar op 1 oktober; dat is een voorbeeld, geen wettekst.
4. *Hoeve en los land (7:325 lid 1). Twijfelgeval.* Een hoeve is 7:313 lid 1: gebouwen, land en landbouw. Los land definieert de tekst niet
   (7:313 lid 3 gebruikt het); wij nemen `Pachtgoed.losLand`, en gebouwen voor de landbouw, omdat 7:313 lid 2 de regels voor
   los land mede op die gebouwen laat gelden. Een schuur voor de landbouw telt dus als los land (zes jaar). Andere lezing: los
   land is alleen land zonder gebouwen; dan heeft een schuur geen wettelijke duur (`none`). Een pacht zonder land én zonder
   gebouwen voor de landbouw heeft ook geen wettelijke duur (`none`). Zijn los land en gebouwen in twee overeenkomsten tussen dezelfde partijen verpacht, dan gelden de
   bepalingen over hoeven voor beide (7:313 lid 3) en is de duur twaalf jaar (`hoeveregels`). Of die twaalf jaar dan vanaf de oude of
   de nieuwe ingang lopen, zegt de tekst niet.
5. *Bijzondere omstandigheden (7:325 lid 4).* De open norm is invoer (`andere`). Een beperking die aan de verpachter door derden
   is opgelegd, is volgens de derde zin geen bijzondere omstandigheid; zij telt niet mee (`beperkingDerden`). Of de algemene
   belangen van de landbouw worden geschaad, is ook invoer.
6. *Goedkeuring en de kortere duur (7:325 lid 3 en lid 4).* Lid 3 eist een vaste einddatum en goedkeuring (`verleend`, het besluit
   van de grondkamer, invoer). Lid 4 beperkt wat die goedkeuring mag inhouden; dat is een eis aan de beschikking
   (`art7_325_lid4_beschikkingVoldoet`), geen tweede voorwaarde in lid 3. Andere lezing: lid 4 is ook een voorwaarde voor de kortere
   duur zelf. Wij houden de twee gescheiden, zodat de aanroeper beide kan toetsen. Wat er
   gebeurt met een beschikking die niet aan lid 4 voldoet, bijvoorbeeld omdat de reden ontbreekt, zegt de tekst niet.
7. *Verlenging telkens vanaf de vorige einddatum (7:325 lid 5). Twijfelgeval.* Elke verlenging telt zes jaar vanaf de vorige
   einddatum, de eerste dag van de nieuwe termijn. Begint die op 29 februari, dan is hij om op 1 maart van een jaar zonder die dag, en
   dan blijft het 1 maart. Andere lezing: telkens vanaf de ingang van de oorspronkelijke termijn; dan is de uitkomst weer 29 februari
   waar die dag bestaat.
8. *Door de rechter verlengde overeenkomst (7:325 lid 6, laatste zin). Twijfelgeval.* Lid 5 geldt daarop uitdrukkelijk. Wij passen
   het toe zonder de duurtoets, ook als de verlengde termijn onder de wettelijke duur blijft. Andere lezing: de duurtoets van lid 5
   ("ten minste de wettelijke duur") gaat wel mee; dan krijgt de door de rechter verlengde overeenkomst alleen verlenging van
   rechtswege als zij ten minste de wettelijke duur heeft.
9. *Een jaar of korter (7:325 lid 7). Twijfelgeval.* Lid 7 zegt "geen verlenging plaats" zonder onderscheid. Wij lezen dat ook als
   geen verlenging door de rechter (lid 6). Andere lezing: lid 7 sluit alleen de verlenging van rechtswege uit.
10. *Rechter (7:325 lid 6).* De periode die de rechter vaststelt, de termijn waarbinnen de pachter vordert, en of de bijzondere
    omstandigheden zich niet hebben voorgedaan en zich niet meer kunnen voordoen, zijn invoer.
11. *Herziening en de tegenprestatie (7:326 lid 1).* Het verzoek kan over alles gaan behalve de tegenprestatie. Beide partijen
    kunnen het doen; de regel kijkt niet naar de partij.
12. *Herziening en 6:258 (7:326 lid 4).* Lid 4 gaat over de vordering bij de rechter op grond van 6:258. Die is er niet voor de andere
    bepalingen dan de tegenprestatie; voor de tegenprestatie en de vergoeding zegt 7:335 hetzelfde (`Pachtonderwerp258`, PachtPrijs). Het
    verzoek aan de grondkamer van lid 1 en 2 staat daar los van, ook als de verzoeker dezelfde onvoorziene omstandigheden noemt. Andere
    lezing: een beroep op 6:258 maakt ook dat verzoek kansloos.
13. *Ingang van de herziening (7:326 lid 3).* De nieuwe termijn begint op de eerste dag ná de vorige (lezing 1).

**Invoer (open normen en besluiten).** De bijzondere omstandigheden (7:325 lid 4 en 7:326 lid 2), of de algemene belangen van de
landbouw worden geschaad, of het algemeen landbouwbelang en het redelijk belang van de andere partij zich verzetten, het
besluit van de grondkamer (`verleend`), de aanvang van de pachtjaren (lezing 3), en de feiten van de vordering op 6:258.

**Niet gemodelleerd.** Of de goedkeuring vóór het aangaan of bij de toetsing wordt verleend (7:325 lid 3, tweede zin); het
tijdstip waarop de grondkamer beslist; de partij die verzoekt (lezing 11).
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (maandenLater)

/-! ## De wettelijke duur (art. 7:325 lid 1) -/

/-- Art. 7:325 lid 1: de pachtovereenkomst geldt voor een bepaalde tijd van twaalf jaren voor een hoeve en zes jaren voor los
land. Hier in maanden: 144 voor een hoeve (7:313 lid 1), 72 voor los land (lezing 4). `hoeveregels`: de bepalingen over hoeven gelden
volgens 7:313 lid 3 ook voor deze overeenkomst; zie `art7_325_lid1_metTweede`. `none`: geen hoeve en geen los land, dus
geen wettelijke duur, of 7:325 geldt niet. -/
@[artikel "7:325" 1]
def art7_325_lid1_minimumMaanden (r : Pachtregime) (p : Pachtgoed) (hoeveregels : Bool := false) : Option Nat :=
  if !r.geldt { artikel := 325, lid := some 1 } then none
  else if art7_313_lid1_hoeve p || hoeveregels then some 144
  else if art7_313_lid2_gebouwGeldtAlsLosLand p || p.losLand then some 72
  else none

/-- Art. 7:325 lid 1 met 7:313 lid 3: de wettelijke duur op dag `op` van de overeenkomst over `a` (gesloten op `geslotenA`), als er tussen
partijen ook een overeenkomst over `b` is (gesloten op `geslotenB`). Vanaf de laatste sluiting gelden de bepalingen over hoeven. `r` is het regime
van de overeenkomst over `a` zonder die tweede; gelden de regels voor hoeven, dan is het gewone pacht (lezing 2 van `PachtLosLand.lean`). -/
@[artikel "7:325" 1, artikel "7:313" 3]
def art7_325_lid1_metTweede (r : Pachtregime) (zelfdePartijen : Bool) (a b : Pachtgoed) (geslotenA geslotenB op : Dag) : Option Nat :=
  let hoeve := (art7_313_lid3_hoeveVanaf zelfdePartijen a b geslotenA geslotenB).any (decide <| · ≤ op)
  art7_325_lid1_minimumMaanden (if hoeve then .gewoon else r) a hoeve

/-- Art. 7:325 lid 1, met lezing 1 en 2: de eerste dag ná de wettelijke duur, die ingaat op `ingang`. `none` als er geen
wettelijke duur is. Met `hoeveregels` (7:313 lid 3) is het gewone pacht, wat `r` ook is. -/
@[artikel "7:325" 1]
def art7_325_lid1_eersteDagNa (r : Pachtregime) (p : Pachtgoed) (ingang : Dag) (hoeveregels : Bool := false) : Option Dag :=
  (art7_325_lid1_minimumMaanden (if hoeveregels then .gewoon else r) p hoeveregels).map (eersteDagNaMaanden ingang)

/-- Art. 7:322 lid 1, tweede deel: is niet voldaan aan art. 7:321 lid 1 (binnen twee maanden inzenden) en wordt de goedkeuring toch
verleend, dan gaat de in artikel 325 bedoelde duur in bij de aanvang van
het pachtjaar volgend op dat waarin de overeenkomst is ingezonden. Dat kan vóór de goedkeuring liggen. `aanvang j` is de aanvang
van pachtjaar `j`, en `inzendingPachtjaar` is het nummer van het pachtjaar van de inzending (lezing 3: invoer). Bij een
tijdige inzending regelt lid 1 niets en geldt de overeengekomen ingang. Dat is ook zo als 7:322 of 7:325 niet geldt: dan is er geen "in artikel 325 bedoelde
duur" (lezing 15 van `PachtGoedkeuring.lean`). -/
@[artikel "7:322" 1]
def art7_322_lid1_ingangDuur (r : Pachtregime) (aangegaan ingezonden overeengekomen : Dag) (aanvang : Nat → Dag) (inzendingPachtjaar : Nat) : Dag :=
  if r.geldt { artikel := 322, lid := some 1 } && r.geldt { artikel := 325, lid := some 1 } && !art7_321_binnenTwee aangegaan ingezonden then aanvang (inzendingPachtjaar + 1) else overeengekomen

/-! ## Langere en kortere duur (art. 7:325 lid 2 en 3) -/

/-- Art. 7:325 lid 2: een pachtovereenkomst kan voor een langere duur worden aangegaan, mits een bepaalde datum van beëindiging
is vastgesteld. `minimum` en `maanden` zijn in maanden; `eindeVast`: die datum is vastgesteld. Zonder 7:325 is er
geen eis. -/
@[artikel "7:325" 2]
def art7_325_lid2_langer (r : Pachtregime) (minimum maanden : Nat) (eindeVast : Bool) : Bool :=
  !r.geldt { artikel := 325, lid := some 2 } || (!(decide (minimum < maanden))) || eindeVast

/-- Art. 7:325 lid 3: een pachtovereenkomst kan voor een kortere duur worden aangegaan, mits een bepaalde datum van beëindiging
is vastgesteld. De kortere duur behoeft de goedkeuring van de grondkamer (`verleend`, invoer). Zonder 7:325 is er geen eis. -/
@[artikel "7:325" 3]
def art7_325_lid3_korter (r : Pachtregime) (minimum maanden : Nat) (eindeVast verleend : Bool) : Bool :=
  !r.geldt { artikel := 325, lid := some 3 } || (!(decide (maanden < minimum))) || (eindeVast && verleend)

/-! ## De goedkeuring van een kortere duur (art. 7:325 lid 4) -/

/-- De feiten die de grondkamer bij een kortere duur heeft. -/
structure Korteduur where
  /-- Bijzondere omstandigheden van het geval, een open norm (invoer). -/
  andere : Bool := false
  /-- Een beperking die aan de verpachter door derden is opgelegd. Volgens art. 7:325 lid 4 derde zin is dat geen bijzondere
  omstandigheid. -/
  beperkingDerden : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:325 lid 4, eerste zin: bijzondere omstandigheden van het geval. Een beperking van derden telt niet mee (derde zin). -/
@[artikel "7:325" 4]
def art7_325_lid4_bijzonder (k : Korteduur) : Bool := k.andere

/-- Art. 7:325 lid 4: de grondkamer verleent goedkeuring aan de kortere duur alleen op grond van bijzondere omstandigheden, en
indien de algemene belangen van de landbouw daardoor niet worden geschaad (`schaadt`). Zij vermeldt de reden in haar beschikking
(`redenVermeld`). `true`: de beschikking voldoet aan lid 4. Het gevolg als zij dat niet doet, staat er niet (lezing 6). -/
@[artikel "7:325" 4]
def art7_325_lid4_beschikkingVoldoet (r : Pachtregime) (k : Korteduur) (schaadt redenVermeld verleend : Bool) : Bool :=
  !r.geldt { artikel := 325, lid := some 4 } || (!verleend) || (art7_325_lid4_bijzonder k && !schaadt && redenVermeld)

/-! ## Verlenging (art. 7:325 lid 5 tot en met 7) -/

/-- Art. 7:325 lid 5: de pachtovereenkomst voor ten minste de wettelijke duur wordt telkens van rechtswege met zes jaren verlengd.
Dat geldt niet na een kortere termijn die de grondkamer heeft goedgekeurd (lid 6, eerste zin). Op een door de rechter verlengde
overeenkomst past lid 5 wel toe (lid 6, laatste zin; lezing 8): `verlengdDoorRechter`. -/
@[artikel "7:325" 5]
def art7_325_lid5_vanRechtswege (r : Pachtregime) (minimum maanden : Nat) (kortGoedgekeurd verlengdDoorRechter : Bool) : Bool :=
  r.geldt { artikel := 325, lid := some 5 } && (verlengdDoorRechter || ((decide (minimum ≤ maanden)) && !kortGoedgekeurd))

/-- Art. 7:325 lid 5: de einddatum schuift zes jaren (72 maanden) op, vanaf de vorige einddatum (lezing 7). -/
@[artikel "7:325" 5]
def art7_325_lid5_verlengd (einde : Dag) : Dag := eersteDagNaMaanden einde 72

/-- Art. 7:325 lid 7: is een termijn van een jaar of korter goedgekeurd, dan vindt geen verlenging plaats (lezing 9). `false`: dit lid houdt verlenging niet tegen; of zij er is, zeggen lid 5 en 6. -/
@[artikel "7:325" 7]
def art7_325_lid7_geenVerlenging (r : Pachtregime) (kortGoedgekeurd : Bool) (maanden : Nat) : Bool :=
  r.geldt { artikel := 325, lid := some 7 } && kortGoedgekeurd && decide (maanden ≤ 12)

/-- Art. 7:325 lid 6: heeft de grondkamer een kortere termijn goedgekeurd, dan vindt geen verlenging van
rechtswege plaats, maar kan de rechter op vordering van de pachter de overeenkomst verlengen voor een door hem vast te stellen
periode (`periodeMaanden`), op grond dat de bijzondere omstandigheden van lid 4 zich niet hebben voorgedaan en zich ook niet meer
kunnen voordoen. De vordering moet binnen de termijn van de grondkamer zijn ingesteld (`binnenTermijn`). Lid 7 sluit de
verlenging na een termijn van een jaar of korter uit (lezing 9). `none`: de rechter verlengt niet. -/
@[artikel "7:325" 6]
def art7_325_lid6_verlengdDoorRechter (r : Pachtregime) (maanden : Nat)
    (kortGoedgekeurd vorderingVanPachter nietVoorgedaan nietMeerMogelijk binnenTermijn : Bool)
    (einde : Dag) (periodeMaanden : Nat) : Option Dag :=
  if r.geldt { artikel := 325, lid := some 6 } && kortGoedgekeurd && vorderingVanPachter && nietVoorgedaan && nietMeerMogelijk && binnenTermijn &&
      !(art7_325_lid7_geenVerlenging r kortGoedgekeurd maanden)
  then some (eersteDagNaMaanden einde periodeMaanden) else none

/-! ## Herziening aan het eind van een termijn (art. 7:326) -/

/-- Art. 7:326 lid 1: telkens voor het verstrijken van een pachttermijn kan de pachter of de verpachter aan de grondkamer verzoeken
andere bepalingen dan die over de tegenprestatie te herzien. `verzoekDag` moet vóór `eersteDagNa` liggen (lezing 1 en 11). -/
@[artikel "7:326" 1]
def art7_326_lid1_verzoekMag (r : Pachtregime) (verzoekDag eersteDagNa : Dag) (overTegenprestatie : Bool) : Bool :=
  r.geldt { artikel := 326, lid := some 1 } && decide (verzoekDag < eersteDagNa) && !overTegenprestatie

/-- Waarover een vordering tot wijziging op grond van art. 6:258 gaat (art. 7:326 lid 4 en 7:335). -/
@[artikel "7:326" 4, artikel "7:335"]
inductive Pachtonderwerp258 where
  /-- De tegenprestatie (art. 7:335). -/
  | tegenprestatie
  /-- De vergoeding van art. 7:389 lid 2 onder c (art. 7:335 en 7:393). -/
  | vergoeding
  /-- De andere bepalingen, waarover art. 7:326 gaat. -/
  | andereBepaling
  deriving DecidableEq, Repr

/-- Art. 7:326 lid 4: "Geen wijziging kan worden gevorderd op grond van artikel 258 van Boek 6": die weg is dicht voor de bepalingen waarover
art. 7:326 gaat, dus andere dan de tegenprestatie (lezing 12). Bij een perceel van ten hoogste een hectare geldt 7:326 niet en blijft die weg open. -/
@[artikel "7:326" 4]
def art7_326_lid4_uitgesloten (r : Pachtregime) (o : Pachtonderwerp258) : Bool :=
  r.geldt { artikel := 326, lid := some 4 } && o == .andereBepaling

/-- Art. 7:326 lid 2: de grondkamer herziet de bepalingen indien de bijzondere omstandigheden van het geval daartoe aanleiding
geven, en noch het algemeen landbouwbelang, noch een redelijk belang van de andere partij zich daartegen verzet. Het verzoek
moet gelden (lid 1). -/
@[artikel "7:326" 2]
def art7_326_lid2_herziet (r : Pachtregime) (verzoekGeldig bijzonder algemeenVerzet redelijkVerzet : Bool) : Bool :=
  r.geldt { artikel := 326, lid := some 2 } && verzoekGeldig && bijzonder && !algemeenVerzet && !redelijkVerzet

/-- Art. 7:326 lid 3: de wijziging gaat in met ingang van de nieuwe pachttermijn, dat is de eerste dag ná de vorige termijn
(lezing 13). -/
@[artikel "7:326" 3]
def art7_326_lid3_ingang (eersteDagNa : Dag) : Dag := eersteDagNa

/-! ## Stellingen over de wettelijke duur (art. 7:325 lid 1) -/

/-- **Een hoeve geldt twaalf jaar (144 maanden), los land zes jaar (72 maanden). Een schuur voor de landbouw telt mee als los land
(7:313 lid 2). Een pachtovereenkomst zonder land en zonder gebouwen voor de landbouw heeft geen wettelijke duur.** -/
theorem art7_325_lid1_twaalfEnZes :
    art7_325_lid1_minimumMaanden .gewoon { gebouwen := true, land := true, landbouw := true } = some 144 ∧
    art7_325_lid1_minimumMaanden .gewoon { land := true, landbouw := true } = some 72 ∧
    art7_325_lid1_minimumMaanden .gewoon { gebouwen := true, landbouw := true } = some 72 ∧
    art7_325_lid1_minimumMaanden .gewoon { gebouwen := true } = none := by
  decide

/-- **Wie in 2020 los land pacht en in 2024 van dezelfde verpachter een schuur, heeft vanaf 2024 voor beide de duur van een hoeve.** Vóór die
dag niet, en ook niet als de schuur van een ander is. -/
theorem art7_325_lid1_landEnSchuur :
    let land : Pachtgoed := { land := true, landbouw := true }
    let schuur : Pachtgoed := { gebouwen := true, landbouw := true }
    let d1 := Datum.nr ⟨2020, 1, 1⟩
    let d2 := Datum.nr ⟨2024, 5, 1⟩
    art7_325_lid1_metTweede .gewoon true land schuur d1 d2 d2 = some 144 ∧
    art7_325_lid1_metTweede .gewoon true schuur land d2 d1 d2 = some 144 ∧
    art7_325_lid1_metTweede .gewoon true land schuur d1 d2 (d2 - 1) = some 72 ∧
    art7_325_lid1_metTweede .gewoon false land schuur d1 d2 d2 = some 72 ∧
    art7_325_lid1_metTweede { klein := true } true land schuur d1 d2 d2 = some 144 ∧ art7_325_lid1_metTweede { klein := true } true land schuur d1 d2 (d2 - 1) = none ∧
    art7_325_lid1_eersteDagNa .gewoon land d1 true = some (Datum.nr ⟨2032, 1, 1⟩) ∧ art7_325_lid1_eersteDagNa { klein := true } land d1 true = some (Datum.nr ⟨2032, 1, 1⟩) := by
  decide +kernel

/-! ## Stellingen over langere en kortere duur (art. 7:325 lid 2 en 3) -/

/-- **Een langere duur kan alleen met een vaste einddatum. Een kortere duur kan alleen met een vaste einddatum en met goedkeuring
van de grondkamer. Bij de wettelijke duur is de vaste einddatum niet nodig.** -/
theorem art7_325_lid2_lid3_duurGrenzen :
    (∀ e : Bool, art7_325_lid2_langer .gewoon 144 162 e = e) ∧
    (∀ e v : Bool, art7_325_lid3_korter .gewoon 144 120 e v = (e && v)) ∧
    art7_325_lid2_langer .gewoon 144 144 false = true ∧
    art7_325_lid3_korter .gewoon 144 144 false false = true := by
  decide

/-! ## Stellingen over de goedkeuring (art. 7:325 lid 4) -/

/-- **Bij een beperking van derden is er geen bijzondere omstandigheid, en een beschikking die verleent, voldoet dan niet aan lid 4. Een
beschikking zonder bijzondere omstandigheden of met schade aan de landbouw, of zonder reden, ook niet. Een beschikking die
niet verleent, eist niets.** -/
theorem art7_325_lid4_eisen :
    art7_325_lid4_bijzonder { beperkingDerden := true } = false ∧
    (∀ schaadt reden : Bool, art7_325_lid4_beschikkingVoldoet .gewoon { beperkingDerden := true } schaadt reden true = false) ∧
    (∀ schaadt reden : Bool, art7_325_lid4_beschikkingVoldoet .gewoon { andere := true } schaadt reden true = (!schaadt && reden)) ∧
    (∀ schaadt reden : Bool, art7_325_lid4_beschikkingVoldoet .gewoon {} schaadt reden false = true) := by
  decide

/-! ## Stellingen over de verlenging (art. 7:325 lid 5 tot en met 7) -/

/-- **Van rechtswege wordt verlengd als de duur ten minste de wettelijke duur is: een hoeve van precies twaalf jaar wel, een
kortere duur niet, ook niet zonder goedkeuring. Een los land van precies zes jaar wordt ook verlengd.** -/
theorem art7_325_lid5_tenMinste :
    art7_325_lid5_vanRechtswege .gewoon 144 144 false false = true ∧
    art7_325_lid5_vanRechtswege .gewoon 144 60 false false = false ∧
    art7_325_lid5_vanRechtswege .gewoon 72 72 false false = true := by
  decide

/-- **Een hoeve die bij een einddatum van 1 oktober 2039 zit, wordt telkens zes jaren verlengd: naar 1 oktober 2045, en daarna
naar 1 oktober 2051.** -/
theorem art7_325_lid5_telkens :
    art7_325_lid5_verlengd (Datum.nr ⟨2039, 10, 1⟩) = Datum.nr ⟨2045, 10, 1⟩ ∧
    art7_325_lid5_verlengd (art7_325_lid5_verlengd (Datum.nr ⟨2039, 10, 1⟩)) = Datum.nr ⟨2051, 10, 1⟩ := by
  decide +kernel

/-- **Zes jaar vanaf 29 februari 2028 duurt tot 1 maart 2034, voor de eerste duur en voor een verlenging.** Daarna blijft het 1 maart (lezing 7). -/
theorem art7_325_lid5_schrikkeldag :
    art7_325_lid1_eersteDagNa .gewoon { land := true, landbouw := true } (Datum.nr ⟨2028, 2, 29⟩) = some (Datum.nr ⟨2034, 3, 1⟩) ∧
    art7_325_lid5_verlengd (Datum.nr ⟨2028, 2, 29⟩) = Datum.nr ⟨2034, 3, 1⟩ ∧
    art7_325_lid5_verlengd (art7_325_lid5_verlengd (Datum.nr ⟨2028, 2, 29⟩)) = Datum.nr ⟨2040, 3, 1⟩ := by
  decide +kernel

/-- **Na een kortere termijn van meer dan een jaar die de grondkamer heeft goedgekeurd, is er geen verlenging van rechtswege, wel
een verlenging door de rechter. Die verlengde overeenkomst krijgt daarna lid 5, ook als zij onder de wettelijke duur blijft (lezing 8, twijfel).** -/
theorem art7_325_lid5_6_verlenging :
    art7_325_lid5_vanRechtswege .gewoon 144 60 true false = false ∧
    art7_325_lid6_verlengdDoorRechter .gewoon 60 true true true true true (Datum.nr ⟨2039, 10, 1⟩) 36 =
      some (Datum.nr ⟨2042, 10, 1⟩) ∧
    art7_325_lid5_vanRechtswege .gewoon 144 60 true true = true := by
  decide +kernel

/-- **Na een kortere termijn van een jaar of korter die de grondkamer heeft goedgekeurd, vindt geen verlenging plaats: niet van
rechtswege (lid 5) en niet door de rechter (lid 6, met lid 7).** -/
theorem art7_325_lid5_6_7_eenJaarGeenVerlenging :
    art7_325_lid7_geenVerlenging .gewoon true 12 = true ∧
    art7_325_lid7_geenVerlenging .gewoon true 13 = false ∧
    art7_325_lid5_vanRechtswege .gewoon 144 12 true false = false ∧
    art7_325_lid6_verlengdDoorRechter .gewoon 12 true true true true true (Datum.nr ⟨2039, 10, 1⟩) 72 = none := by
  decide +kernel

/-! ## Stellingen over de herziening (art. 7:326) -/

/-- **Een verzoek mag tot de dag vóór de eerste dag ná de termijn, en nooit over de tegenprestatie.** -/
theorem art7_326_lid1_voorHetVerstrijken :
    art7_326_lid1_verzoekMag .gewoon (Datum.nr ⟨2039, 9, 30⟩) (Datum.nr ⟨2039, 10, 1⟩) false = true ∧
    art7_326_lid1_verzoekMag .gewoon (Datum.nr ⟨2039, 10, 1⟩) (Datum.nr ⟨2039, 10, 1⟩) false = false ∧
    art7_326_lid1_verzoekMag .gewoon (Datum.nr ⟨2039, 9, 1⟩) (Datum.nr ⟨2039, 10, 1⟩) true = false := by
  decide +kernel

/-- **Een herziening na een geldig verzoek gaat in op een dag ná dat verzoek.** -/
theorem art7_326_lid1_lid3_ingangNaVerzoek (r : Pachtregime) (verzoekDag eersteDagNa : Dag)
    (h : art7_326_lid1_verzoekMag r verzoekDag eersteDagNa false = true) :
    verzoekDag < art7_326_lid3_ingang eersteDagNa := by
  simp only [art7_326_lid1_verzoekMag, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

/-- **De herziening gaat in op de eerste dag van een verlenging van zes jaren, want die dag is de eerste dag ná de vorige termijn.** -/
theorem art7_326_lid3_325_lid5_koppel :
    art7_326_lid3_ingang (art7_325_lid5_verlengd (Datum.nr ⟨2039, 10, 1⟩)) = Datum.nr ⟨2045, 10, 1⟩ := by
  decide +kernel

/-- **De herziening vraagt bijzondere omstandigheden, en geen verzet van het algemeen landbouwbelang of van de andere partij.** -/
theorem art7_326_lid2_voorwaarden :
    art7_326_lid2_herziet .gewoon true true false false = true ∧
    art7_326_lid2_herziet .gewoon true true true false = false ∧
    art7_326_lid2_herziet .gewoon true true false true = false ∧
    art7_326_lid2_herziet .gewoon true false false false = false ∧
    art7_326_lid2_herziet .gewoon false true false false = false := by
  decide

/-! ## Los land zonder 7:325 of 7:326 (art. 7:395 tot en met 7:397) -/

/-- **Alleen gewone pacht van los land heeft een wettelijke duur van zes jaar en wordt van rechtswege verlengd.** Bij een hectare, bij bieten en onder 7:397 loopt de pacht af op de
afgesproken dag, mag zij korter of langer zijn zonder goedkeuring van die duur, en kan ook de rechter haar niet verlengen. -/
theorem art7_325_losLand :
    let land : Pachtgoed := { land := true, landbouw := true }
    let begin := Datum.nr ⟨2026, 4, 1⟩
    let eind := Datum.nr ⟨2029, 4, 1⟩
    vijfRegimes.map (art7_325_lid1_minimumMaanden · land) = [some 72, none, none, none, none] ∧
    vijfRegimes.map (art7_325_lid1_eersteDagNa · land begin) = [some (Datum.nr ⟨2032, 4, 1⟩), none, none, none, none] ∧
    vijfRegimes.map (art7_325_lid1_metTweede · false land land begin begin begin) = [some 72, none, none, none, none] ∧
    vijfRegimes.map (art7_325_lid2_langer · 72 120 false) = [false, true, true, true, true] ∧
    vijfRegimes.map (art7_325_lid3_korter · 72 36 true false) = [false, true, true, true, true] ∧
    vijfRegimes.map (art7_325_lid4_beschikkingVoldoet · {} false true true) = [false, true, true, true, true] ∧
    vijfRegimes.map (art7_325_lid5_vanRechtswege · 72 72 false false) = [true, false, false, false, false] ∧
    vijfRegimes.map (art7_325_lid6_verlengdDoorRechter · 36 true true true true true eind 36) = [some (Datum.nr ⟨2032, 4, 1⟩), none, none, none, none] ∧
    vijfRegimes.map (art7_325_lid7_geenVerlenging · true 12) = [true, false, false, false, false] := by
  decide +kernel

/-- **Alleen bij een perceel van ten hoogste een hectare valt 7:326 weg.** De grondkamer herziet daar geen bepalingen, maar een beroep op 6:258 is er voor die bepalingen niet
uitgesloten. Bij bieten en onder 7:397 gaat het zoals bij gewone pacht. -/
theorem art7_326_losLand :
    vijfRegimes.map (art7_326_lid1_verzoekMag · (Datum.nr ⟨2032, 3, 31⟩) (Datum.nr ⟨2032, 4, 1⟩) false) = [true, false, true, true, true] ∧
    vijfRegimes.map (art7_326_lid2_herziet · true true false false) = [true, false, true, true, true] ∧
    vijfRegimes.map (art7_326_lid4_uitgesloten · .andereBepaling) = [true, false, true, true, true] := by
  decide +kernel

/-- **Te laat inzenden verschuift de duur alleen als 7:325 geldt.** Onder 7:397 blijft de afgesproken ingang staan, al geldt 7:322 daar wel. -/
theorem art7_322_lid1_ingangDuur_losLand :
    let afgesproken := Datum.nr ⟨2026, 4, 1⟩
    let volgend := Datum.nr ⟨2027, 10, 1⟩
    vijfRegimes.map (art7_322_lid1_ingangDuur · (Datum.nr ⟨2026, 3, 1⟩) (Datum.nr ⟨2026, 11, 1⟩) afgesproken (fun j => Datum.nr ⟨j, 10, 1⟩) 2026) =
      [volgend, afgesproken, afgesproken, afgesproken, afgesproken] := by
  decide +kernel

/-! ## Samenhang met 7:322 en de duur (art. 7:322 lid 1 en 2, met 7:325) -/

/-- **Wordt een te laat ingezonden pacht goedgekeurd, dan vervalt het gevolg van 7:322 lid 1, en de duur van 7:325 loopt twaalf jaar vanaf de
aanvang van het volgende pachtjaar. Was de inzending op tijd, dan loopt zij vanaf de overeengekomen dag.** De grondkamer kan op verzoek in
bijzondere gevallen een eerder tijdstip bepalen (7:322 lid 2); welk, is invoer. De pachtjaren beginnen hier op 1 oktober (lezing 3; geen
wettekst). -/
theorem art7_322_325_koppel :
    let aanvang : Nat → Dag := fun j => Datum.nr ⟨j, 10, 1⟩
    let hoeve : Pachtgoed := { gebouwen := true, land := true, landbouw := true }
    let aangegaan := Datum.nr ⟨2026, 3, 1⟩
    let laat := Datum.nr ⟨2026, 11, 1⟩
    let peil := Datum.nr ⟨2026, 12, 1⟩
    art7_322_lid1_gevolg .gewoon .aangaan aangegaan (some laat) false peil = some ⟨false, true, false⟩ ∧
    art7_322_lid1_gevolg .gewoon .aangaan aangegaan (some laat) true peil = none ∧
    art7_325_lid1_eersteDagNa .gewoon hoeve (art7_322_lid1_ingangDuur .gewoon aangegaan laat aangegaan aanvang 2026) = some (Datum.nr ⟨2039, 10, 1⟩) ∧
    art7_325_lid1_eersteDagNa .gewoon hoeve (art7_322_lid1_ingangDuur .gewoon aangegaan (Datum.nr ⟨2026, 4, 1⟩) aangegaan aanvang 2025) =
      some (Datum.nr ⟨2038, 3, 1⟩) ∧
    art7_322_lid2_eerder .gewoon true true = true := by
  decide +kernel

end Wetgeving.BurgerlijkWetboek
