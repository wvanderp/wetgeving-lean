import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verhaal
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verjaring
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Verbintenissen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.AannemingVanWerk
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidAfwijken

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 2: aansprakelijkheid voor loon in een keten (art. 7:616a–7:616f)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

**Nummering.** Partij 0 is de werkgever, partij 1 zijn opdrachtgever of wederpartij (art. 7:616a), partij 2 de naast hogere, en zo verder. De laatste partij handelt niet in opdracht van een ander.

**Lezingen.**
1. *"de werkgever of diens opdrachtgever" (7:616b lid 2).* Een hogere partij komt pas in beeld als het bij de werkgever én bij zijn opdrachtgever is mislukt. Zij zijn ieder voor het geheel aansprakelijk, dus zolang een van beiden kan betalen, is de vordering
   niet mislukt. Andere lezing: een van de twee is genoeg ("of").
2. *Woonplaats en register (7:616b lid 2 onder a en b).* Onder a geldt als woonplaats én werkelijk verblijf onbekend zijn. Onder b geldt als iemand in geen van beide registers staat.
3. *Niet kunnen instellen (7:616b lid 2).* Een vordering is ook niet geslaagd als zij door onderdeel a niet kon worden ingesteld (zie lid 4 onder b). Bij de andere onderdelen moet zij zijn ingesteld.
4. *"telkens" (7:616b lid 4 onder c).* De werknemer moet elke partij hebben aangesproken voor wie de weg van lid 2 openstond, niet ook de partijen daarboven. Andere lezing: alle partijen onder de hoogste.
5. *Zes maanden na de dag (7:616b lid 5).* Geteld zoals het jaar van lid 4: vanaf de dag na de mededeling, en aanspreken kan als de zes maanden om zijn. Andere lezing: een dag eerder.
6. *Drie maanden (7:616b lid 5).* In elk van de drie maanden is een van de twee grenzen onderschreden; dat hoeft niet steeds dezelfde te zijn. Andere lezing: drie maanden lang dezelfde.
7. *De vervoerder die met de afzender contracteerde (7:616b lid 1).* De opsomming noemt hem niet met die naam. Schakelt hij een ander in, dan is hij in die tweede vervoerovereenkomst zelf de afzender (art. 8:20 en 8:1090), dus hij telt mee. Andere lezing: hij
   valt buiten artikel 7:616b.
8. *Twee weken (7:616e lid 2).* Een wettelijke termijn: eindigt zij in een weekend of op een feestdag, dan loopt zij door (Algemene termijnenwet). Gegevens die later komen, nemen de bevoegdheid niet weg.
9. *Aanneming van werk (7:616a en 7:616b).* De overeenkomst van art. 7:750 lid 1, dus tegen een prijs in geld.

**Invoer.** Of het loon iemand te verwijten is, of arbeid "ter uitvoering van" de overeenkomst is verricht, en of uit de boedel nog kan worden betaald. De vervoerovereenkomsten staan in Boek 8 (art. 8:20, 8:60 en 8:1090), dat nog niet in Lean staat.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## De overeenkomst en de partijen (art. 7:616a en 7:616b) -/

/-- De twee soorten ketens: de eerste en de tweede zin van art. 7:616a lid 1 en 7:616b lid 1. -/
@[artikel "7:616a" 1, artikel "7:616b" 1]
inductive Ketensoort where
  /-- Opdracht of aanneming van werk. -/
  | werk
  /-- Goederenvervoer over de weg, of het doen vervoeren van goederen over de weg. -/
  | wegvervoer
  deriving DecidableEq, Repr

/-- De overeenkomst waarvoor de werknemer werkt. -/
@[artikel "7:616a" 1, artikel "7:616b" 1]
structure Ketencontract where
  contract : Contract
  /-- Bij vervoeren of doen vervoeren: het gaat om goederen, en over de weg. -/
  goederenOverDeWeg : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:616a lid 1 en 7:616b lid 1: welk soort keten geeft deze overeenkomst? `none`: geen, zoals bij koop, bewaarneming, personenvervoer of een arbeidsovereenkomst. -/
@[artikel "7:616a" 1, artikel "7:616b" 1]
def Ketencontract.soort (c : Ketencontract) : Option Ketensoort :=
  if art7_400_opdracht c.contract || art7_750_aanneming c.contract then some .werk
  else match c.contract.prestatie with
    | .werk .vervoer false _ => if c.goederenOverDeWeg then some .wegvervoer else none
    | _ => none

/-- **Schoonmaken, bouwen en goederen over de weg vervoeren vallen eronder, een bus vol reizigers, een vrachtschip, een opslagloods en een koop niet.** -/
theorem art7_616a_lid1_contracten (z : Werkduur) : let s (w : Werksoort) (weg : Bool) := (Ketencontract.mk ⟨.werk w false z, .geld⟩ weg).soort
    s .dienst false = some .werk ∧ s .stoffelijkWerk false = some .werk ∧ s .vervoer true = some .wegvervoer ∧ s .vervoer false = none ∧ s .bewaren false = none ∧ s .uitgeven false = none ∧
    (Ketencontract.mk ⟨.zaakGeven, .geld⟩ false).soort = none ∧ (Ketencontract.mk ⟨.werk .vervoer true .onbepaald, .geld⟩ true).soort = none := by cases z <;> decide

/-- In welke rol een partij boven de werkgever in de keten staat. -/
@[artikel "7:616b" 1]
inductive Ketenrol where
  | opdrachtgever
  | afzender
  | opdrachtgeverVanExpediteur
  | expediteur
  /-- "de vervoerder die niet de vervoerovereenkomst heeft gesloten met de afzender, maar aan wie de vervoerder de uitvoering … heeft toevertrouwd" -/
  | ondervervoerder
  /-- De vervoerder die met de afzender contracteerde en het werk doorgaf: tegenover wie hij inschakelt, is hij afzender (lezing 7). -/
  | hoofdvervoerder
  | ander
  deriving DecidableEq, Repr

/-- Art. 7:616b lid 1: noemt de wet deze rol bij dit soort keten? -/
@[artikel "7:616b" 1]
def Ketenrol.genoemd (r : Ketenrol) : Ketensoort → Bool
  | .werk => r == .opdrachtgever
  | .wegvervoer => [.afzender, .opdrachtgeverVanExpediteur, .expediteur, .ondervervoerder, .hoofdvervoerder].contains r

/-- Een partij in de keten: de werkgever zelf, of een opdrachtgever of wederpartij. -/
@[artikel "7:616a" 2, artikel "7:616a" 3, artikel "7:616b" 2, artikel "7:616b" 3, artikel "7:616b" 6]
structure Ketenpartij where
  rol : Ketenrol := .opdrachtgever
  natuurlijkPersoon : Bool := false
  /-- Hij handelt in de uitoefening van een beroep of bedrijf. -/
  beroepOfBedrijf : Bool := true
  /-- Wat in rechte aannemelijk is gemaakt over de vraag of het hem niet kan worden verweten dat het loon niet is voldaan. `none`: niets; dan blijft hij aansprakelijk. -/
  nietVerwijtbaar : Option Bool := none
  bekendeWoonplaats : Bool := true
  bekendWerkelijkVerblijf : Bool := true
  inHandelsregister : Bool := true
  inBuitenlandsRegister : Bool := false
  failliet : Bool := false
  /-- Het loon kan "door vereffening van de overige baten … worden voldaan". -/
  uitBatenTeVoldoen : Bool := false
  /-- Bij onherroepelijke uitspraak veroordeeld tot voldoening van dit loon. -/
  onherroepelijkVeroordeeld : Bool := false
  tenUitvoerTeLeggen : Bool := true
  /-- De werknemer heeft tegen hem een vordering ingesteld. -/
  ingesteld : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:616a lid 3 en 7:616b lid 6: "een natuurlijke persoon die niet handelt in de uitoefening van een beroep of bedrijf". -/
@[artikel "7:616a" 3, artikel "7:616b" 6]
def Ketenpartij.particulier (p : Ketenpartij) : Bool := p.natuurlijkPersoon && !p.beroepOfBedrijf

/-- Art. 7:616a lid 2 en 3 en 7:616b lid 3 en 6: is deze opdrachtgever of wederpartij niet aansprakelijk, hoewel hij in de keten zit? Het bewijsrisico ligt bij hem. -/
@[artikel "7:616a" 2, artikel "7:616a" 3, artikel "7:616b" 3, artikel "7:616b" 6]
def Ketenpartij.ontkomt (p : Ketenpartij) : Bool := p.particulier || p.nietVerwijtbaar == some true

/-- De keten boven een werkgever wiens loon niet is betaald. -/
@[artikel "7:616a" 1, artikel "7:616b" 1]
structure Keten where
  contract : Ketencontract := { contract := ⟨.werk .dienst false .bepaald, .geld⟩ }
  /-- De arbeid is verricht in dienst van de werkgever "ter uitvoering van" de overeenkomst of overeenkomsten. -/
  terUitvoering : Bool := true
  werkgever : Ketenpartij := {}
  /-- Partij 1, partij 2, enzovoort; de laatste handelt niet in opdracht van een ander. -/
  hogere : List Ketenpartij
  deriving DecidableEq, Repr

/-- Partij `n` van de keten. -/
@[artikel "7:616b" 1]
def Keten.partij (k : Keten) (n : Nat) : Option Ketenpartij := (k.werkgever :: k.hogere)[n]?

/-- Het nummer van "de opdrachtgever, of de wederpartij … die niet handelt in opdracht van een andere opdrachtgever of wederpartij". -/
@[artikel "7:616b" 4, artikel "7:616e" 1]
def Keten.hoogste (k : Keten) : Nat := k.hogere.length

/-- Art. 7:616a en 7:616b lid 1, 3 en 6: is partij `n` aansprakelijk voor het loon? De volgorde waarin dat kan worden ingeroepen, staat in `Ketengeschil.gronden`. De werkgever is het altijd al (art. 7:616). -/
@[artikel "7:616a" 1, artikel "7:616a" 2, artikel "7:616a" 3, artikel "7:616b" 1, artikel "7:616b" 3, artikel "7:616b" 6]
def Keten.aansprakelijk (k : Keten) (n : Nat) : Bool := match n with
  | 0 => true
  | n + 1 => k.terUitvoering && k.contract.soort.any fun s => k.hogere[n]?.any fun p => !p.ontkomt && (n == 0 || p.rol.genoemd s)

/-- **De opdrachtgever moet zelf aannemelijk maken dat hem niets valt te verwijten; blijft dat in het midden, dan betaalt hij.** Wie thuis een klusbedrijf inhuurt, is nooit aansprakelijk; een tandarts die zijn praktijk laat verbouwen, een stichting of een bv wel. -/
theorem art7_616a_lid2_lid3 : let k (p : Ketenpartij) : Keten := { hogere := [{}, p] }; let d (p : Ketenpartij) : Keten := { hogere := [p] }
    [({} : Ketenpartij), { nietVerwijtbaar := some false }, { nietVerwijtbaar := some true }, { natuurlijkPersoon := true, beroepOfBedrijf := false }, { natuurlijkPersoon := true }, { beroepOfBedrijf := false }].map (fun p => ((d p).aansprakelijk 1, (k p).aansprakelijk 2)) =
      [(true, true), (true, true), (false, false), (false, false), (true, true), (true, true)] ∧
    ({ hogere := [{}], terUitvoering := false } : Keten).aansprakelijk 1 = false ∧ ({ hogere := [{}], contract := { contract := ⟨.zaakGeven, .geld⟩ } } : Keten).aansprakelijk 1 = false ∧
    ({ hogere := [{}] } : Keten).aansprakelijk 2 = false := by decide

/-- **In een vervoersketen noemt de wet vijf rollen, en een opdrachtgever die daar niet bij hoort, is niet aansprakelijk.** In een gewone keten telt alleen wie opdrachtgever is. -/
theorem art7_616b_lid1_rollen : let weg (r : Ketenrol) : Keten := { contract := { contract := ⟨.werk .vervoer false .geen, .geld⟩, goederenOverDeWeg := true }, hogere := [{ rol := .ander }, { rol := r }] }
    [Ketenrol.afzender, .opdrachtgeverVanExpediteur, .expediteur, .ondervervoerder, .hoofdvervoerder, .opdrachtgever, .ander].map (fun r => (weg r).aansprakelijk 2) = [true, true, true, true, true, false, false] ∧
    (weg .ander).aansprakelijk 1 = true ∧ [Ketenrol.opdrachtgever, .afzender, .expediteur, .ander].map (fun r => ({ hogere := [{}, { rol := r }] } : Keten).aansprakelijk 2) = [true, false, false, false] := by decide

/-! ## Hoofdelijk (art. 7:616a lid 1) -/

/-- Art. 7:616a lid 1: hoe de werkgever en partij 1 tegenover de werknemer zijn verbonden. De wet wijkt hier af van de gelijke delen van art. 6:6. `none`: partij 1 is niet aansprakelijk. -/
@[artikel "7:616a" 1, artikel "6:6" 2]
def Keten.verdeling (k : Keten) : Option VerdelingAansprakelijkheid := if k.aansprakelijk 1 then some (art6_6_verdeling false (some .hoofdelijk) none false) else none

/-- **De werknemer kan zijn hele loon bij de opdrachtgever halen, niet maar de helft** (art. 6:6 en 6:7). Zonder 7:616a zouden twee schuldenaren ieder voor de helft verbonden zijn. Wat de werkgever al betaalde, gaat eraf. -/
theorem art7_616a_hoofdelijk (k : Keten) (loon betaald : Nat) (h : k.aansprakelijk 1 = true) :
    k.verdeling.map (·.teVorderen loon 2) = some (loon, 1) ∧ (art6_6_verdeling false none none false).teVorderen loon 2 = (loon, 2) ∧
    art6_7_restMedeschuld loon betaald 0 none false false = loon - betaald := by
  simp [Keten.verdeling, h, art6_6_verdeling, VerdelingAansprakelijkheid.teVorderen, art6_7_restMedeschuld]

/-- **Een particulier is niet hoofdelijk verbonden**, hoe groot het loon ook is. -/
theorem art7_616a_particulier (loon : Nat) : (({ hogere := [{ natuurlijkPersoon := true, beroepOfBedrijf := false }] } : Keten).verdeling.map (·.teVorderen loon 2)) = none := rfl

/-! ## De volgorde in de keten (art. 7:616b lid 2) -/

/-- Art. 7:616b lid 2 onder a tot en met e: waarom een vordering niet is geslaagd. -/
@[artikel "7:616b" 2]
inductive Mislukreden where
  /-- a: geen bekende woonplaats of bekend werkelijk verblijf. -/
  | onvindbaar
  /-- b: in geen register ingeschreven. -/
  | nietIngeschreven
  /-- c: failliet, en het loon kan niet uit de overige baten worden voldaan. -/
  | faillissement
  /-- d: onherroepelijk veroordeeld, maar de uitspraak kan niet ten uitvoer worden gelegd. -/
  | nietUitvoerbaar
  /-- e: alleen bij een opdrachtgever of wederpartij: niet aansprakelijk. -/
  | nietAansprakelijk
  deriving DecidableEq, Repr

/-- Art. 7:616b lid 2: welke omstandigheden doen zich bij partij `n` voor? -/
@[artikel "7:616b" 2]
def Keten.redenen (k : Keten) (n : Nat) : List Mislukreden := (k.partij n).elim [] fun p =>
  (if !p.bekendeWoonplaats && !p.bekendWerkelijkVerblijf then [.onvindbaar] else []) ++
  (if !p.inHandelsregister && !p.inBuitenlandsRegister then [.nietIngeschreven] else []) ++
  (if p.failliet && !p.uitBatenTeVoldoen then [.faillissement] else []) ++
  (if p.onherroepelijkVeroordeeld && !p.tenUitvoerTeLeggen then [.nietUitvoerbaar] else []) ++
  (if !k.aansprakelijk n then [.nietAansprakelijk] else [])

vereist Handelsregisterwet2007 art "2" voor Keten.redenen omdat "art. 7:616b lid 2 onder b: inschrijving in het handelsregister"
vereist Faillissementswet art "1" voor Keten.redenen omdat "art. 7:616b lid 2 onder c: in staat van faillissement verklaard"

/-- Art. 7:616b lid 2: is de vordering tegen partij `n` niet geslaagd door een van die omstandigheden? Zij moet zijn ingesteld, of door onderdeel a niet kunnen worden ingesteld. -/
@[artikel "7:616b" 2]
def Keten.mislukt (k : Keten) (n : Nat) : Bool := let r := k.redenen n
  !r.isEmpty && (r.contains .onvindbaar || (k.partij n).any (·.ingesteld))

/-- Art. 7:616b lid 2: staat de weg naar partij `n` open volgens de volgorde? Alleen "de naast hogere", als het bij iedereen daaronder is mislukt. Partij 1 valt onder art. 7:616a. -/
@[artikel "7:616b" 2]
def Keten.volgordeOpen (k : Keten) (n : Nat) : Bool := decide (2 ≤ n) && (k.partij n).isSome && (List.range n).all k.mislukt

/-- **Elk onderdeel heeft eigen eisen.** Een bekend verblijf of een buitenlands register is genoeg om vindbaar te zijn; een faillissement waarin het loon nog kan worden betaald, telt niet, en een vonnis dat nog kan worden uitgevoerd of nog niet onherroepelijk is, ook niet. -/
theorem art7_616b_lid2_onderdelen : let r (p : Ketenpartij) := ({ hogere := [p, {}] } : Keten).redenen 1
    r {} = [] ∧ r { bekendeWoonplaats := false, bekendWerkelijkVerblijf := false } = [.onvindbaar] ∧ r { bekendeWoonplaats := false } = [] ∧ r { bekendWerkelijkVerblijf := false } = [] ∧
    r { inHandelsregister := false } = [.nietIngeschreven] ∧ r { inHandelsregister := false, inBuitenlandsRegister := true } = [] ∧
    r { failliet := true } = [.faillissement] ∧ r { failliet := true, uitBatenTeVoldoen := true } = [] ∧
    r { onherroepelijkVeroordeeld := true, tenUitvoerTeLeggen := false } = [.nietUitvoerbaar] ∧ r { onherroepelijkVeroordeeld := true } = [] ∧ r { tenUitvoerTeLeggen := false } = [] ∧
    r { nietVerwijtbaar := some true } = [.nietAansprakelijk] ∧ r { natuurlijkPersoon := true, beroepOfBedrijf := false } = [.nietAansprakelijk] := by decide

/-- **De werkgever zelf kan nooit "niet aansprakelijk" zijn**: onderdeel e geldt alleen voor een opdrachtgever of wederpartij. -/
theorem art7_616b_lid2_e_nietWerkgever (k : Keten) : (k.redenen 0).contains .nietAansprakelijk = false := by
  obtain ⟨c, t, p, h⟩ := k
  simp only [Keten.redenen, Keten.partij, Keten.aansprakelijk, List.getElem?_cons_zero, Option.elim_some]
  repeat' split
  all_goals simp_all

/-- Een partij die failliet is, en bij wie uit de boedel niets meer te halen is. -/
def faillietePartij : Ketenpartij := { failliet := true }

/-- **De werknemer klimt tree voor tree.** Is alleen de werkgever failliet, dan blijft hij bij diens opdrachtgever. Pas als het ook daar mislukt, is de volgende aan de beurt, en nooit meteen de top. Zonder ingestelde vordering telt een faillissement niet, maar wie spoorloos is, hoeft niet te worden gedagvaard. -/
theorem art7_616b_lid2_volgorde : let open_ (k : Keten) := [1, 2, 3, 4].map k.volgordeOpen
    open_ { werkgever := faillietePartij, hogere := [{}, {}, {}] } = [false, false, false, false] ∧
    open_ { werkgever := faillietePartij, hogere := [faillietePartij, {}, {}] } = [false, true, false, false] ∧
    open_ { werkgever := faillietePartij, hogere := [faillietePartij, { nietVerwijtbaar := some true }, {}] } = [false, true, true, false] ∧
    open_ { hogere := [faillietePartij, {}, {}] } = [false, false, false, false] ∧
    open_ { werkgever := faillietePartij, hogere := [{ failliet := true, ingesteld := false }, {}, {}] } = [false, false, false, false] ∧
    open_ { werkgever := faillietePartij, hogere := [{ bekendeWoonplaats := false, bekendWerkelijkVerblijf := false, ingesteld := false }, {}, {}] } = [false, true, false, false] := by decide

/-! ## Rechtstreeks naar de top (art. 7:616b lid 4 en 5) -/

/-- Art. 7:616b lid 4 onder b: wat de werknemer de hoogste partij meedeelt. -/
@[artikel "7:616b" 4]
inductive Mededelingsinhoud where
  /-- "dat hij een vordering op grond van artikel 616a lid 1 heeft ingesteld" -/
  | ingesteld
  /-- "dat hij die niet heeft kunnen instellen vanwege een omstandigheid als bedoeld in lid 2 onderdeel a" -/
  | nietKunnenInstellen
  | ietsAnders
  deriving DecidableEq, Repr

/-- De mededeling aan de hoogste opdrachtgever of wederpartij. -/
@[artikel "7:616b" 4]
structure Ketenmededeling where
  op : Dag
  schriftelijkOfElektronisch : Bool := true
  aanHoogste : Bool := true
  inhoud : Mededelingsinhoud := .ingesteld
  deriving DecidableEq, Repr

/-- Het loon over één maand, in centen. -/
@[artikel "7:616b" 5]
structure Loonmaand where
  verschuldigd : Nat
  /-- Het toepasselijke minimumloon, bedoeld in art. 7 van de Wet minimumloon en minimumvakantiebijslag. -/
  minimumloon : Nat
  voldaan : Nat
  deriving DecidableEq, Repr

vereist WetMinimumloonEnMinimumvakantiebijslag art "7" voor Loonmaand omdat "art. 7:616b lid 5: het toepasselijke minimumloon"

/-- Art. 7:616b lid 5: is in deze maand "minder dan de helft van het verschuldigde loon of minder dan 70 procent van het toepasselijke minimumloon" voldaan? -/
@[artikel "7:616b" 5]
def Loonmaand.ernstigTekort (m : Loonmaand) : Bool := decide (2 * m.voldaan < m.verschuldigd) || decide (10 * m.voldaan < 7 * m.minimumloon)

/-- Art. 7:616b lid 5: "gedurende ten minste drie opeenvolgende maanden". De lijst bevat alle maanden op volgorde. -/
@[artikel "7:616b" 5]
def drieErnstigeMaanden : List Loonmaand → Bool
  | a :: b :: c :: rest => (a.ernstigTekort && b.ernstigTekort && c.ernstigTekort) || drieErnstigeMaanden (b :: c :: rest)
  | _ => false

/-- **Precies de helft en precies 70% zijn genoeg betaald, een cent minder niet.** Een van de twee grenzen is genoeg, en de drie maanden moeten aaneensluiten. -/
theorem art7_616b_lid5_grenzen : let m (v : Nat) : Loonmaand := { verschuldigd := 400000, minimumloon := 200000, voldaan := v }; let laag (v : Nat) : Loonmaand := { verschuldigd := 200000, minimumloon := 200000, voldaan := v }
    (m 200000).ernstigTekort = false ∧ (m 199999).ernstigTekort = true ∧ (laag 140000).ernstigTekort = false ∧ (laag 139999).ernstigTekort = true ∧
    drieErnstigeMaanden [m 0, m 0] = false ∧ drieErnstigeMaanden [m 400000, m 0, laag 139999, m 0] = true ∧ drieErnstigeMaanden [m 0, m 0, m 400000, m 0, m 0] = false := by decide

/-! ## Gegevens over de keten (art. 7:616e) -/

/-- Art. 7:616e lid 1: de gegevens over één partij: haar nummer, naam, en woonplaats of werkelijk verblijf. -/
@[artikel "7:616e" 1]
structure Partijgegevens where
  over : Nat
  naam : Bool := true
  woonplaats : Bool := true
  werkelijkVerblijf : Bool := false
  deriving DecidableEq, Repr

/-- Een verzoek van de werknemer aan partij `aan`, en het antwoord. -/
@[artikel "7:616e" 1, artikel "7:616e" 2]
structure Gegevensverzoek where
  aan : Nat
  gevraagdOp : Dag
  /-- "Met het oog op het instellen van een vordering als bedoeld in artikel 616a of artikel 616b" -/
  voorVordering : Bool := true
  antwoordOp : Option Dag := none
  schriftelijkOfElektronisch : Bool := true
  gegevens : List Partijgegevens := []
  deriving DecidableEq, Repr

/-- Art. 7:616e lid 1: over wie moet partij `n` gegevens geven? Onder a over degenen met wie zij zelf een overeenkomst sloot (bij vervoer: iedere wederpartij), onder b over de hoogste partij. -/
@[artikel "7:616e" 1]
def Keten.moetNoemen (k : Keten) (n : Nat) : List Nat :=
  (List.range (k.hoogste + 1)).filter fun j => decide (n ≤ k.hoogste) && j != n && (j == k.hoogste || j + 1 == n || j == n + 1 || (k.contract.soort == some .wegvervoer && decide (1 ≤ j)))

/-- Art. 7:616e lid 1 en 2: heeft de partij uiterlijk op dag `uiterlijk` alles schriftelijk of elektronisch verstrekt? -/
@[artikel "7:616e" 1]
def Gegevensverzoek.beantwoord (v : Gegevensverzoek) (k : Keten) (uiterlijk : Dag) : Bool :=
  v.antwoordOp.any (fun a => decide (a ≤ uiterlijk)) && v.schriftelijkOfElektronisch &&
    (k.moetNoemen v.aan).all fun j => v.gegevens.any fun g => g.over == j && g.naam && (g.woonplaats || g.werkelijkVerblijf)

/-- Art. 7:616e lid 2: de laatste dag van de "twee weken na het verzoek", met de Algemene termijnenwet. -/
@[artikel "7:616e" 2]
def Gegevensverzoek.laatsteDag (v : Gegevensverzoek) : Dag := (AlgemeneTermijnenwet.einddag v.gevraagdOp (.weken 2)).getD v.gevraagdOp

/-- Art. 7:616e lid 2: kan de werknemer partij `v.aan` op dag `op` buiten de volgorde om aanspreken omdat zij niet op tijd antwoordde? Niet "de werkgever". -/
@[artikel "7:616e" 2]
def Gegevensverzoek.zwijgtTeLang (v : Gegevensverzoek) (k : Keten) (op : Dag) : Bool := v.voorVordering && v.aan != 0 && decide (v.laatsteDag < op) && !v.beantwoord k v.laatsteDag

/-- **Wie in het midden van de keten zit, noemt zijn beide buren en de top.** In een vervoersketen noemt hij elke wederpartij. De werkgever noemt zijn opdrachtgever en de top, de top alleen wie onder hem zit. -/
theorem art7_616e_lid1_wie : let k : Keten := { hogere := [{}, {}, {}, {}] }
    [0, 1, 2, 4, 5].map k.moetNoemen = [[1, 4], [0, 2, 4], [1, 3, 4], [3], []] ∧
    ({ k with contract := { contract := ⟨.werk .vervoer false .geen, .geld⟩, goederenOverDeWeg := true } } : Keten).moetNoemen 3 = [1, 2, 4] ∧
    ({ k with contract := { contract := ⟨.werk .vervoer false .geen, .geld⟩, goederenOverDeWeg := true } } : Keten).moetNoemen 0 = [1, 2, 3, 4] := by decide

/-- **Gegevens over de verkeerde partijen zijn geen antwoord, en zwijgen is het ook niet.** -/
theorem art7_616e_lid1_antwoord : let k : Keten := { hogere := [{}, {}, {}] }; let v (op : Option Dag) (over : List Nat) : Gegevensverzoek := { aan := 2, gevraagdOp := 1, antwoordOp := op, gegevens := over.map fun n => { over := n } }
    (v (some 5) [1, 3]).beantwoord k 5 = true ∧ (v (some 6) [1, 3]).beantwoord k 5 = false ∧ (v none [1, 3]).beantwoord k 5 = false ∧ (v (some 5) [0, 2]).beantwoord k 5 = false := by decide

/-! ## Wie kan de werknemer nu aanspreken? -/

/-- Een geschil over onbetaald loon in een keten, op dag `op`. -/
@[artikel "7:616b" 4, artikel "7:616b" 5, artikel "7:616e" 2]
structure Ketengeschil where
  keten : Keten
  op : Dag
  /-- Het loon is inmiddels voldaan. -/
  voldaan : Bool := false
  mededeling : Option Ketenmededeling := none
  /-- Het loon waarover de vordering gaat, per maand en op volgorde. -/
  maanden : List Loonmaand := []
  verzoeken : List Gegevensverzoek := []
  deriving DecidableEq, Repr

/-- Art. 7:616b lid 4 onder a, b en c: is aan deze drie eisen voldaan? -/
@[artikel "7:616b" 4]
def Ketengeschil.topVoorbereid (g : Ketengeschil) (m : Ketenmededeling) : Bool := let k := g.keten
  k.mislukt 0 && k.mislukt 1 &&
  (m.schriftelijkOfElektronisch && m.aanHoogste && match m.inhoud with
    | .ingesteld => [0, 1].any fun n => (k.partij n).any (·.ingesteld)
    | .nietKunnenInstellen => [0, 1].any fun n => (k.redenen n).contains .onvindbaar
    | .ietsAnders => false) &&
  (List.range k.hoogste).all fun n => !k.volgordeOpen n || (k.partij n).any (·.ingesteld) || (k.redenen n).contains .onvindbaar

/-- Art. 7:616b lid 4 onder d en lid 5: is er genoeg tijd verstreken na de mededeling? Een jaar, of zes maanden bij een ernstig tekort in drie opeenvolgende maanden. -/
@[artikel "7:616b" 4, artikel "7:616b" 5]
def Ketengeschil.wachttijdOm (g : Ketengeschil) (m : Ketenmededeling) : Bool :=
  decide (termijnEinde m.op 1 < g.op) || (drieErnstigeMaanden g.maanden && decide (termijnEindeMaanden m.op 6 < g.op))

/-- Op welke grond een partij nu kan worden aangesproken. -/
@[artikel "7:616a" 1, artikel "7:616b" 2, artikel "7:616b" 4, artikel "7:616b" 5, artikel "7:616e" 2]
inductive Ketengrond where
  /-- Art. 7:616a: de werkgever en zijn eigen opdrachtgever. -/
  | direct
  /-- Art. 7:616b lid 2. -/
  | volgorde
  /-- Art. 7:616b lid 4 en 5. -/
  | rechtstreeksNaarTop
  /-- Art. 7:616e lid 2. -/
  | zweegOverKeten
  deriving DecidableEq, Repr

/-- Op welke gronden kan de werknemer partij `n` nu aanspreken? Leeg als zij niet aansprakelijk is, als het loon is voldaan of als zij nog niet aan de beurt is. -/
@[artikel "7:616a" 1, artikel "7:616b" 2, artikel "7:616b" 4, artikel "7:616b" 5, artikel "7:616e" 2]
def Ketengeschil.gronden (g : Ketengeschil) (n : Nat) : List Ketengrond := if g.voldaan || !g.keten.aansprakelijk n then [] else
  (if n ≤ 1 then [.direct] else []) ++ (if g.keten.volgordeOpen n then [.volgorde] else []) ++
  (if 2 ≤ n && n == g.keten.hoogste && g.mededeling.any (fun m => g.topVoorbereid m && g.wachttijdOm m) then [.rechtstreeksNaarTop] else []) ++
  (if 2 ≤ n && g.verzoeken.any (fun v => v.aan == n && v.zwijgtTeLang g.keten g.op) then [.zweegOverKeten] else [])

/-- Een keten van vier: de werkgever en zijn opdrachtgever zijn failliet, partij 2 is aangesproken maar betaalt niet, en partij 3 is de top. -/
def voorbeeldketen : Keten := { werkgever := faillietePartij, hogere := [faillietePartij, {}, {}] }

/-- **Een jaar na de mededeling mag de werknemer partij 2 overslaan; bij drie maanden nauwelijks loon al na zes maanden.** Mededeling op 15 januari 2026: de top kan vanaf 16 januari 2027 worden aangesproken, of vanaf 16 juli 2026. -/
theorem art7_616b_lid4_lid5_termijn : let tekort : Loonmaand := { verschuldigd := 300000, minimumloon := 200000, voldaan := 0 }
    let g (op : Datum) (m : List Loonmaand) : Ketengeschil := { keten := voorbeeldketen, op := op.nr, mededeling := some { op := Datum.nr ⟨2026, 1, 15⟩ }, maanden := m }
    (g ⟨2027, 1, 15⟩ []).gronden 3 = [] ∧ (g ⟨2027, 1, 16⟩ []).gronden 3 = [.rechtstreeksNaarTop] ∧ (g ⟨2026, 7, 15⟩ [tekort, tekort, tekort]).gronden 3 = [] ∧
    (g ⟨2026, 7, 16⟩ [tekort, tekort, tekort]).gronden 3 = [.rechtstreeksNaarTop] ∧ (g ⟨2026, 7, 16⟩ [tekort, tekort]).gronden 3 = [] ∧
    ({ g ⟨2027, 1, 16⟩ [] with voldaan := true } : Ketengeschil).gronden 3 = [] ∧ (g ⟨2027, 1, 16⟩ []).gronden 2 = [.volgorde] := by decide +kernel

/-- **Een mededeling op 28 februari 2027 loopt tot en met 29 februari 2028, en een van 31 augustus loopt zes maanden tot en met 28 februari.** -/
theorem art7_616b_lid4_maandeinde : let m (d : Datum) : Ketenmededeling := { op := d.nr }; let tekort : Loonmaand := { verschuldigd := 300000, minimumloon := 200000, voldaan := 0 }
    let om (med op : Datum) (l : List Loonmaand) : Bool := ({ keten := voorbeeldketen, op := op.nr, maanden := l } : Ketengeschil).wachttijdOm (m med)
    om ⟨2027, 2, 28⟩ ⟨2028, 2, 29⟩ [] = false ∧ om ⟨2027, 2, 28⟩ ⟨2028, 3, 1⟩ [] = true ∧ om ⟨2026, 8, 31⟩ ⟨2027, 2, 28⟩ [tekort, tekort, tekort] = false ∧ om ⟨2026, 8, 31⟩ ⟨2027, 3, 1⟩ [tekort, tekort, tekort] = true ∧
    om ⟨2028, 2, 29⟩ ⟨2029, 2, 28⟩ [] = false ∧ om ⟨2028, 2, 29⟩ ⟨2029, 3, 1⟩ [] = true := by decide +kernel

/-- **Alle vier de eisen van lid 4 zijn nodig.** Is de eerste vordering niet mislukt, is de top mondeling of over iets anders ingelicht, is een ander ingelicht, of is partij 2 overgeslagen hoewel zij aan de beurt was, dan helpt het jaar wachten niet. -/
theorem art7_616b_lid4_cumulatief : let g (k : Keten) (m : Ketenmededeling) : List Ketengrond := ({ keten := k, op := 5000, mededeling := some m } : Ketengeschil).gronden 3
    g voorbeeldketen { op := 1000 } = [.rechtstreeksNaarTop] ∧ g { voorbeeldketen with werkgever := {} } { op := 1000 } = [] ∧ g { voorbeeldketen with hogere := [{}, {}, {}] } { op := 1000 } = [] ∧
    g voorbeeldketen { op := 1000, schriftelijkOfElektronisch := false } = [] ∧ g voorbeeldketen { op := 1000, aanHoogste := false } = [] ∧ g voorbeeldketen { op := 1000, inhoud := .ietsAnders } = [] ∧
    g voorbeeldketen { op := 1000, inhoud := .nietKunnenInstellen } = [] ∧ g { voorbeeldketen with hogere := [{ faillietePartij with bekendeWoonplaats := false, bekendWerkelijkVerblijf := false }, {}, {}] } { op := 1000, inhoud := .nietKunnenInstellen } = [.rechtstreeksNaarTop] ∧
    g { voorbeeldketen with hogere := [faillietePartij, { ingesteld := false }, {}] } { op := 1000 } = [] := by decide +kernel

/-- **De werkgever en zijn opdrachtgever kunnen meteen worden aangesproken, de top pas na een mededeling.** Bij een van de eerste twee de vordering hebben ingesteld is genoeg als de ander spoorloos is, en ook een spoorloze werkgever alleen is reden om mee te delen dat instellen niet kon. In een
keten met maar een partij boven de opdrachtgever is die de top. -/
theorem art7_616b_lid4_wieIngesteld : let weg : Ketenpartij := { bekendeWoonplaats := false, bekendWerkelijkVerblijf := false, ingesteld := false }
    let g (w d : Ketenpartij) (rest : List Ketenpartij) (m : Option Ketenmededeling) : Ketengeschil := { keten := { werkgever := w, hogere := d :: rest }, op := 5000, mededeling := m }
    let p := faillietePartij
    [0, 1, 2, 3].map (g {} {} [{}, {}] none).gronden = [[.direct], [.direct], [], []] ∧ (g p p [{}, {}] none).gronden 3 = [] ∧
    (g p weg [{}, {}] (some { op := 1000 })).gronden 3 = [.rechtstreeksNaarTop] ∧ (g weg p [{}, {}] (some { op := 1000 })).gronden 3 = [.rechtstreeksNaarTop] ∧ (g weg weg [{}, {}] (some { op := 1000 })).gronden 3 = [] ∧
    (g weg p [{}, {}] (some { op := 1000, inhoud := .nietKunnenInstellen })).gronden 3 = [.rechtstreeksNaarTop] ∧ (g p p [{}] (some { op := 1000 })).gronden 2 = [.volgorde, .rechtstreeksNaarTop] := by decide +kernel

/-- **Ook na een jaar betaalt een top niet die particulier is of aannemelijk maakt dat hem niets valt te verwijten**: lid 3 en 6 gelden ook bij lid 4. -/
theorem art7_616b_lid3_bijLid4 (p : Ketenpartij) (h : p.ontkomt = true) (g : Ketengeschil) (hk : g.keten.hogere = [faillietePartij, {}, p]) : g.gronden 3 = [] := by
  have : g.keten.aansprakelijk 3 = false := by
    simp only [Keten.aansprakelijk, hk]
    cases g.keten.terUitvoering <;> cases g.keten.contract.soort <;> simp [h]
  simp [Ketengeschil.gronden, this]

/-- **Wie binnen twee weken niet zegt hoe de keten in elkaar zit, kan meteen zelf worden aangesproken**, ook als lager in de keten nog niemand is aangesproken. Gevraagd op maandag 2 maart 2026: antwoorden kan tot en met 16 maart. Gevraagd op zaterdag 7 maart: tot en met maandag 23 maart. Een onvolledig of mondeling antwoord is
geen antwoord. De werkgever valt er niet onder; die is al aansprakelijk. -/
theorem art7_616e_lid2_zwijgen : let vraag : Gegevensverzoek := { aan := 2, gevraagdOp := Datum.nr ⟨2026, 3, 2⟩ }; let alles : List Partijgegevens := [{ over := 1 }, { over := 3, woonplaats := false, werkelijkVerblijf := true }]
    let g (v : Gegevensverzoek) (op : Datum) : List Ketengrond := ({ keten := { hogere := [{}, {}, {}] }, op := op.nr, verzoeken := [v] } : Ketengeschil).gronden 2
    let antwoord (d : Datum) : Gegevensverzoek := { vraag with antwoordOp := some d.nr, gegevens := alles }
    g vraag ⟨2026, 3, 16⟩ = [] ∧ g vraag ⟨2026, 3, 17⟩ = [.zweegOverKeten] ∧ g (antwoord ⟨2026, 3, 16⟩) ⟨2026, 3, 30⟩ = [] ∧ g (antwoord ⟨2026, 3, 17⟩) ⟨2026, 3, 30⟩ = [.zweegOverKeten] ∧
    g { antwoord ⟨2026, 3, 9⟩ with gegevens := [{ over := 1 }] } ⟨2026, 3, 17⟩ = [.zweegOverKeten] ∧ g { antwoord ⟨2026, 3, 9⟩ with schriftelijkOfElektronisch := false } ⟨2026, 3, 17⟩ = [.zweegOverKeten] ∧
    g { antwoord ⟨2026, 3, 9⟩ with gegevens := [{ over := 1, naam := false }, { over := 3 }] } ⟨2026, 3, 17⟩ = [.zweegOverKeten] ∧
    Gegevensverzoek.laatsteDag { vraag with gevraagdOp := Datum.nr ⟨2026, 3, 7⟩ } = Datum.nr ⟨2026, 3, 23⟩ ∧ g { vraag with voorVordering := false } ⟨2026, 3, 17⟩ = [] ∧
    Gegevensverzoek.zwijgtTeLang { vraag with aan := 0 } { hogere := [{}, {}, {}] } (Datum.nr ⟨2026, 3, 30⟩) = false := by decide +kernel

/-! ## Welk recht geldt (art. 7:616c) -/

/-- De artikelen over de keten. -/
@[artikel "7:616c" 1]
inductive Ketenartikel where
  | a616a | a616b | a616c | a616d | a616e | a616f
  deriving DecidableEq, Repr

/-- Art. 7:616c lid 1: "de artikelen 616a, 616b en 616d tot en met 616f". -/
@[artikel "7:616c" 1]
def Ketenartikel.ongeachtRecht (a : Ketenartikel) : Bool := [.a616a, .a616b, .a616d, .a616e, .a616f].contains a

/-- Waar de arbeid en het vervoer plaatsvinden, en welk recht de overeenkomsten beheerst. -/
@[artikel "7:616c" 1, artikel "7:616c" 2]
structure Ketenligging where
  arbeidInNederland : Bool := true
  /-- Het recht dat op de overeenkomsten van toepassing is, is Nederlands recht. -/
  nederlandsRecht : Bool := false
  /-- Bij goederenvervoer over de weg: of de laadplaats en de losplaats in Nederland liggen. -/
  vervoer : Option (Bool × Bool) := none
  deriving DecidableEq, Repr

/-- Art. 7:616c: geldt dit artikel? Bij arbeid in Nederland ongeacht het toepasselijke recht, behalve bij vervoer met laad- én losplaats buiten Nederland. Daarbuiten alleen als Nederlands recht de overeenkomsten beheerst. -/
@[artikel "7:616c" 1, artikel "7:616c" 2]
def Ketenligging.geldt (l : Ketenligging) (a : Ketenartikel) : Bool :=
  l.nederlandsRecht || (a.ongeachtRecht && l.arbeidInNederland && !l.vervoer.any fun (laad, los) => !laad && !los)

/-- **Een buitenlandse rechtskeuze helpt een opdrachtgever niet als hier wordt gewerkt.** Een rit van Keulen naar Antwerpen over Nederlandse wegen valt erbuiten, een rit van Keulen naar Rotterdam of andersom niet. -/
theorem art7_616c_rechtskeuze : let g (l : Ketenligging) := [Ketenartikel.a616a, .a616b, .a616c, .a616d, .a616e, .a616f].map l.geldt
    g {} = [true, true, false, true, true, true] ∧ g { vervoer := some (false, false) } = List.replicate 6 false ∧
    [(false, true), (true, false), (true, true)].map (fun v => ({ vervoer := some v } : Ketenligging).geldt .a616a) = [true, true, true] ∧
    g { arbeidInNederland := false } = List.replicate 6 false ∧ g { arbeidInNederland := false, nederlandsRecht := true } = List.replicate 6 true := by decide

/-! ## Verhaal (art. 7:616d) -/

/-- Art. 7:616d: op wie kan partij `n`, die een vordering op grond van art. 7:616b voldeed, verhaal nemen? Op de werkgever, en op elke andere opdrachtgever of wederpartij bij wie de vordering niet slaagde door onderdeel a, b of d. -/
@[artikel "7:616d"]
def Keten.verhaalOp (k : Keten) (n : Nat) : List Nat := if n < 2 || k.hoogste < n then [] else
  (List.range (k.hoogste + 1)).filter fun j => j == 0 || (j != n && k.mislukt j && (k.redenen j).any fun r => [.onvindbaar, .nietIngeschreven, .nietUitvoerbaar].contains r)

/-- **Op een failliete tussenschakel of een die niets te verwijten viel, is geen verhaal**: onderdeel c en e staan niet in 7:616d. Op de werkgever is altijd verhaal, ook als hij failliet is. -/
theorem art7_616d_nietCenE : let v (p : Ketenpartij) := ({ werkgever := faillietePartij, hogere := [p, {}] } : Keten).verhaalOp 2
    v { bekendeWoonplaats := false, bekendWerkelijkVerblijf := false } = [0, 1] ∧ v { inHandelsregister := false } = [0, 1] ∧ v { onherroepelijkVeroordeeld := true, tenUitvoerTeLeggen := false } = [0, 1] ∧
    v faillietePartij = [0] ∧ v { nietVerwijtbaar := some true } = [0] ∧ v { faillietePartij with inHandelsregister := false } = [0, 1] ∧ ({ werkgever := faillietePartij, hogere := [faillietePartij, {}] } : Keten).verhaalOp 1 = [] := by decide

/-- **Het verhaal gaat over alle goederen van de werkgever, terwijl die van een failliete tussenschakel buiten bereik blijven.** Zonder wet of overeenkomst kan een schuldeiser alleen bij de goederen van zijn eigen schuldenaar (art. 3:276), en 7:616d wijst aan wie dat zijn. -/
theorem art7_616d_goederen : let bereikbaar (j : Nat) := art3_276_verhaalbaar ((voorbeeldketen.verhaalOp 2).contains j) false
    bereikbaar 0 = true ∧ bereikbaar 1 = false ∧ bereikbaar 3 = false := by decide

/-- **Wie als directe opdrachtgever betaalt, valt onder art. 6:10 en niet onder 7:616d.** Gaat het loon intern alleen de werkgever aan, dan krijgt hij alles terug; 7:616d noemt alleen een vordering op grond van 7:616b. -/
theorem art7_616d_directe (k : Keten) (loon : Nat) : k.verhaalOp 1 = [] ∧ (art6_10_bijdrage loon 0 loon loon 0 false).1 = loon := by simp [Keten.verhaalOp, art6_10_bijdrage]

/-! ## Geen afwijking (art. 7:616f) -/

/-- Art. 7:616f: "Elk beding in strijd met de artikelen 616a tot en met 616e is nietig". -/
@[artikel "7:616f"]
def art7_616f_dwang : Arbeidsdwang := .dwingend (some .nietig)

/-- **Afspreken dat de opdrachtgever niet aansprakelijk is, kan nergens, ook niet in een cao, en een beding in het voordeel van de werknemer is net zo goed nietig.** Bij een gewone beschermende bepaling van titel 10 zou dat laatste wel gelden. -/
theorem art7_616f_elkBeding (b : Afspraakbron) (nadeel : Bool) : art7_616f_dwang.beding b nadeel = .nietig ∧ Arbeidsdwang.nooitTenNadele.beding b false = .geldig := by cases b <;> cases nadeel <;> exact ⟨rfl, by decide⟩

end Wetgeving.BurgerlijkWetboek
