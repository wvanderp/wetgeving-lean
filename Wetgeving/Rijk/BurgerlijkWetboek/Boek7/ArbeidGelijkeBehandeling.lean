import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidAlgemeen

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 4: gelijke behandeling (art. 7:646, 7:648 en 7:649)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Art. 7:647 is vervallen.

**Lezingen.**
1. *Zes gevallen (7:646 lid 1).* De opsomming is volledig: alleen aangaan, onderricht, arbeidsvoorwaarden, arbeidsomstandigheden, bevordering en opzegging. Tussen "arbeidsomstandigheden" en "bij de bevordering" ontbreekt een komma; wij lezen twee gevallen. Andere lezing: arbeidsomstandigheden bij de bevordering, zodat
   de gewone arbeidsomstandigheden er niet onder vallen.
2. *Bedingen (7:646 lid 3 en 4).* Deze uitzonderingen gelden alleen voor een beding, niet voor ander gedrag van de werkgever, zoals een keuze tussen sollicitanten. Andere lezing: lid 4 dekt elk voorkeursbeleid, zoals art. 5 lid 1 van de Wet gelijke behandeling van mannen en vrouwen, dat van "onderscheid" spreekt.
3. *Intimidatie en lid 4 (7:646 lid 13).* Lid 13 noemt alleen lid 2 en 3. Wij passen ook lid 4 niet op intimidatie toe: intimidatie is volgens lid 7 en 8 gedrag, en geen beding dat vrouwen voorrang geeft. Andere lezing: naar de letter sluit lid 13 lid 4 niet uit (`art7_646_lid13_letterlijk`).
4. *Intimidatie en lid 1 (7:646 lid 6).* Het verbod van intimidatie is een deel van het verbod van direct onderscheid en geldt dus in dezelfde zes gevallen; gedrag op het werk valt onder de arbeidsomstandigheden. Wie zich op dit verbod beroept, beroept zich op lid 1 (lid 14). Andere lezing: lid 6 is een eigen verbod, ook
   buiten die gevallen, en lid 14 beschermt wie zich erop beroept dan niet. Ook wie zich op de nietigheid van lid 11 beroept, beroept zich op lid 1.
5. *Feiten aanvoeren (7:646 lid 12).* De feiten moeten vaststaan volgens art. 149 Rv: niet voldoende betwist of bewezen. Andere lezing: aanvoeren is genoeg.
6. *Voorwaarden (7:648 en 7:649).* Art. 7:648 gaat over de voorwaarden bij aangaan, voortzetten en opzeggen; de arbeidsvoorwaarden zijn voorwaarden waaronder de overeenkomst wordt voortgezet. Art. 7:649 gaat over de arbeidsvoorwaarden, en daartoe rekenen wij ook het opzeggen: art. 7:681 lid 1 onder c spreekt
   van een opzegging "in strijd met artikel 646, 648 of 649", en die verwijzing zou anders geen betekenis hebben. Voor het aangaan en voortzetten is zo'n aanwijzing er niet. Andere lezing: opzeggen valt er niet onder, omdat art. 7:646 "de arbeidsvoorwaarden" en "de opzegging" apart noemt en art. 7:648 het opzeggen
   met zoveel woorden noemt; dan is een opzegging nooit in strijd met art. 7:649.
7. *Doel of gevolg (7:646 lid 7).* Na "tot doel of gevolg heeft" volgen twee zinnen met "dat", verbonden door "en". Beide moeten samen het doel zijn, of samen het gevolg. Andere, ruimere lezing: het is ook genoeg als de ene het doel is en de andere het gevolg.
8. *Respectievelijk (7:646 lid 2).* Art. 5 lid 3 van de Wet gelijke behandeling van mannen en vrouwen noemt eerst "beroepsactiviteiten en hiervoor noodzakelijke opleidingen" en dan "respectievelijk opleiden voor geestelijke ambten dan wel beroepsactiviteiten die … zijn aangewezen". Woord voor woord gekoppeld klopt dat niet: dan
   horen de beroepsactiviteiten bij het opleiden. Wij laten beide soorten gelden, zowel bij het aangaan als bij onderricht. Andere lezing: de volgorde is omgedraaid bedoeld, zodat het opleiden alleen bij onderricht telt en de aangewezen activiteiten alleen bij het aangaan.

**Invoer.** Open normen en feiten: een vergelijkbare situatie, een legitiem doel, passend, noodzakelijk, evenredig, een redelijke verhouding, en bij 7:648 en 7:649 "objectief gerechtvaardigd", want daar geeft de tekst geen eisen. Ook invoer is of een beroepsactiviteit is aangewezen bij de maatregel van
bestuur van art. 5 lid 3 van de Wet gelijke behandeling van mannen en vrouwen. Die maatregel is niet gezocht, en die wet staat nog niet in Lean.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wat onderscheid is (art. 7:646 lid 5 tot en met 8) -/

/-- Waarom iemand anders wordt behandeld (art. 7:646 lid 5 onder b). -/
@[artikel "7:646" 5]
inductive Onderscheidsgrond where
  | geslacht | zwangerschap | bevalling | moederschap
  deriving DecidableEq, Repr

/-- "tot doel of gevolg": of iets het doel is, en of het het gevolg is. -/
@[artikel "7:646" 7, artikel "7:646" 8]
structure Strekking where
  doel : Bool := false
  gevolg : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:646 lid 8: heeft het gedrag dit tot doel of tot gevolg? -/
@[artikel "7:646" 8]
def Strekking.aanwezig (s : Strekking) : Bool := s.doel || s.gevolg

/-- Art. 7:646 lid 7: heeft het gedrag de twee dingen samen tot doel, of samen tot gevolg (lezing 7)? -/
@[artikel "7:646" 7]
def Strekking.samen (a b : Strekking) : Bool := (a.doel && b.doel) || (a.gevolg && b.gevolg)

/-- Wat er gebeurt: een behandeling, een regel, gedrag, of de opdracht daartoe. -/
@[artikel "7:646" 5, artikel "7:646" 7, artikel "7:646" 8]
inductive Onderscheidsgedraging where
  /-- Lid 5 onder b: iemand wordt om deze reden op een `andere` wijze behandeld dan een ander "in een vergelijkbare situatie wordt, is of zou worden behandeld". Die ander hoeft dus niet te bestaan. -/
  | behandeling (grond : Onderscheidsgrond) (andere vergelijkbareSituatie : Bool)
  /-- Lid 5 onder c: een ogenschijnlijk neutrale bepaling, maatstaf of handelwijze. `treftBijzonder`: zij treft personen van een bepaald geslacht in vergelijking met anderen bijzonder. -/
  | neutraleMaatstaf (treftBijzonder : Bool)
  /-- Lid 7: gedrag. `waardigheid`: de waardigheid wordt aangetast. `omgeving`: "en dat een bedreigende, vijandige, beledigende, vernederende of kwetsende omgeving wordt gecreëerd". -/
  | intimidatie (verbandMetGeslacht : Bool) (waardigheid omgeving : Strekking)
  /-- Lid 8: verbaal, non-verbaal of fysiek gedrag. Een bedreigende situatie is hier een voorbeeld ("in het bijzonder wanneer") en geen eis. -/
  | seksueleIntimidatie (seksueleConnotatie : Bool) (waardigheid : Strekking)
  /-- Lid 5 onder a: "alsmede de opdracht daartoe". -/
  | opdracht (tot : Onderscheidsgedraging)
  deriving Repr

/-- De soorten onderscheid die de uitzonderingen uit elkaar houden. -/
@[artikel "7:646" 5, artikel "7:646" 6]
inductive Onderscheidsvorm where
  | direct
  | indirect
  /-- Lid 6: intimidatie of seksuele intimidatie. Het verbod daarvan hoort bij dat van direct onderscheid. -/
  | intimidatie
  deriving DecidableEq, Repr

/-- Art. 7:646 lid 5 tot en met 8: welk onderscheid is dit? `none`: geen. Bij zwangerschap, bevalling en moederschap is geen vergelijking nodig: dat is "mede" direct onderscheid. -/
@[artikel "7:646" 5, artikel "7:646" 6, artikel "7:646" 7, artikel "7:646" 8]
def Onderscheidsgedraging.vorm : Onderscheidsgedraging → Option Onderscheidsvorm
  | .behandeling grond andere vergelijkbaar => if andere && (grond != .geslacht || vergelijkbaar) then some .direct else none
  | .neutraleMaatstaf treft => if treft then some .indirect else none
  | .intimidatie verband waardigheid omgeving => if verband && waardigheid.samen omgeving then some .intimidatie else none
  | .seksueleIntimidatie seksueel waardigheid => if seksueel && waardigheid.aanwezig then some .intimidatie else none
  | .opdracht tot => tot.vorm

/-- **Een zwangere werkneemster hoeft geen man aan te wijzen die beter af was; bij gewoon onderscheid naar geslacht moet de situatie vergelijkbaar zijn.** -/
theorem art7_646_lid5_zwangerschap (g : Onderscheidsgrond) (v : Bool) : (Onderscheidsgedraging.behandeling g false v).vorm = none ∧ (Onderscheidsgedraging.behandeling g true true).vorm = some .direct ∧
    ((Onderscheidsgedraging.behandeling g true false).vorm = some .direct ↔ g ≠ .geslacht) ∧ (Onderscheidsgedraging.neutraleMaatstaf v).vorm = (if v then some .indirect else none) := by
  cases g <;> cases v <;> decide

/-- **Intimidatie vraagt twee dingen, seksuele intimidatie maar één.** Bij lid 7 moeten de aangetaste waardigheid én de vijandige omgeving samen het doel zijn, of samen het gevolg; is het een alleen bedoeld en het ander alleen het gevolg, dan is dat niet genoeg (lezing 7). Bij lid 8 is de aangetaste waardigheid genoeg, als doel of als gevolg. -/
theorem art7_646_lid7_lid8 : let ja : List Strekking := [{ doel := true }, { gevolg := true }, { doel := true, gevolg := true }]
    (∀ w ∈ ja, (Onderscheidsgedraging.seksueleIntimidatie true w).vorm = some .intimidatie ∧ (Onderscheidsgedraging.seksueleIntimidatie false w).vorm = none ∧ (Onderscheidsgedraging.intimidatie true w {}).vorm = none ∧
      (Onderscheidsgedraging.intimidatie true {} w).vorm = none ∧ (Onderscheidsgedraging.intimidatie true w w).vorm = some .intimidatie ∧ (Onderscheidsgedraging.intimidatie false w w).vorm = none ∧ (Onderscheidsgedraging.intimidatie true w { doel := true, gevolg := true }).vorm = some .intimidatie) ∧
    (Onderscheidsgedraging.intimidatie true { doel := true } { gevolg := true }).vorm = none ∧ (Onderscheidsgedraging.intimidatie true { gevolg := true } { doel := true }).vorm = none ∧
    (Onderscheidsgedraging.seksueleIntimidatie true {}).vorm = none := by decide

/-- **Wie opdracht geeft om onderscheid te maken, maakt het zelf**, ook als de opdracht via een ander loopt. -/
theorem art7_646_lid5_opdracht (g : Onderscheidsgedraging) : (Onderscheidsgedraging.opdracht g).vorm = g.vorm ∧ (Onderscheidsgedraging.opdracht (.opdracht g)).vorm = g.vorm := ⟨rfl, rfl⟩

/-! ## Het verbod en de uitzonderingen (art. 7:646 lid 1 tot en met 4, 10, 11 en 13) -/

/-- Waarbij de werkgever onderscheid maakt (art. 7:646 lid 1, lezing 1). -/
@[artikel "7:646" 1]
inductive Onderscheidsmoment where
  | aangaan
  /-- "het verstrekken van onderricht aan de werknemer" -/
  | onderricht
  | arbeidsvoorwaarden | arbeidsomstandigheden | bevordering | opzegging
  /-- Iets dat lid 1 niet noemt. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 5 lid 3 van de Wet gelijke behandeling van mannen en vrouwen: waarvoor een kenmerk van het geslacht een beroepsvereiste kan zijn (lezing 8). -/
@[artikel "7:646" 2]
inductive Beroepsactiviteit where
  /-- "opleiden voor geestelijke ambten" -/
  | opleidenGeestelijkAmbt
  /-- "beroepsactiviteiten die bij algemene maatregel van bestuur zijn aangewezen" -/
  | aangewezen
  /-- Al het andere, ook een geestelijk ambt zelf als het niet is aangewezen. -/
  | andere
  deriving DecidableEq, Repr

/-- Een beroep op een kenmerk dat met het geslacht te maken heeft (art. 7:646 lid 2). -/
@[artikel "7:646" 2]
structure Beroepsvereiste where
  /-- Het onderscheid is gebaseerd op een kenmerk dat verband houdt met het geslacht. -/
  kenmerkVanGeslacht : Bool := true
  /-- "wegens de aard van de betrokken specifieke beroepsactiviteiten of de context waarin deze worden uitgevoerd" -/
  wegensAardOfContext : Bool := true
  wezenlijk : Bool := true
  bepalend : Bool := true
  doelLegitiem : Bool := true
  evenredig : Bool := true
  activiteit : Beroepsactiviteit := .aangewezen
  deriving DecidableEq, Repr

/-- Art. 7:646 lid 2: voldoet het vereiste aan alles, ook aan art. 5 lid 3 van de Wet gelijke behandeling van mannen en vrouwen? -/
@[artikel "7:646" 2]
def Beroepsvereiste.voldoet (b : Beroepsvereiste) : Bool :=
  b.kenmerkVanGeslacht && b.wegensAardOfContext && b.wezenlijk && b.bepalend && b.doelLegitiem && b.evenredig && b.activiteit != .andere

/-- Een beding dat vrouwelijke werknemers voorrang geeft (art. 7:646 lid 4). -/
@[artikel "7:646" 4]
structure Voorkeursbeding where
  /-- Het beding beoogt "vrouwelijke werknemers in een bevoorrechte positie … te plaatsen". -/
  beoogtVoorrangVrouwen : Bool := true
  /-- "ten einde nadelen op te heffen of te verminderen" -/
  tegenNadelen : Bool := true
  /-- Het onderscheid staat "in een redelijke verhouding … tot het beoogde doel". -/
  redelijkeVerhouding : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:646 lid 4: voldoet het voorkeursbeding? -/
@[artikel "7:646" 4]
def Voorkeursbeding.voldoet (v : Voorkeursbeding) : Bool := v.beoogtVoorrangVrouwen && v.tegenNadelen && v.redelijkeVerhouding

/-- De rechtvaardiging van indirect onderscheid (art. 7:646 lid 10). -/
@[artikel "7:646" 10]
structure Rechtvaardiging where
  legitiemDoel : Bool := true
  passend : Bool := true
  noodzakelijk : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:646 lid 10: een legitiem doel, en middelen die "passend en noodzakelijk" zijn. -/
@[artikel "7:646" 10]
def Rechtvaardiging.objectief (r : Rechtvaardiging) : Bool := r.legitiemDoel && r.passend && r.noodzakelijk

/-- Een geval van mogelijk onderscheid door de werkgever, met alles wat hij ervoor aanvoert. -/
@[artikel "7:646" 1]
structure Onderscheidsgeval where
  gedraging : Onderscheidsgedraging
  moment : Onderscheidsmoment
  /-- Het verbod richt zich tot "de werkgever", ook als een ander voor hem handelt. -/
  doorWerkgever : Bool := true
  /-- Het onderscheid zit in een beding. -/
  inBeding : Bool := false
  /-- Lid 2. -/
  vereiste : Option Beroepsvereiste := none
  /-- Lid 3: het beding heeft betrekking "op de bescherming van de vrouw, met name in verband met zwangerschap of moederschap". -/
  beschermtVrouw : Bool := false
  /-- Lid 4. -/
  voorkeur : Option Voorkeursbeding := none
  /-- Lid 10. -/
  rechtvaardiging : Option Rechtvaardiging := none
  deriving Repr

/-- Art. 7:646 lid 13: de leden die "niet van toepassing" zijn op het verbod van intimidatie. -/
@[artikel "7:646" 13]
def art7_646_lid13_uitgesloten : List Nat := [2, 3]

/-- Art. 7:646 lid 2, 3, 4, 10 en 13: de leden waarop de werkgever zich met succes beroept. `nietBijIntimidatie`: de leden die bij intimidatie niet gelden; naast die van lid 13 rekenen wij daar lid 4 toe (lezing 3). -/
@[artikel "7:646" 2, artikel "7:646" 3, artikel "7:646" 4, artikel "7:646" 10, artikel "7:646" 13]
def Onderscheidsgeval.uitzonderingen (o : Onderscheidsgeval) (nietBijIntimidatie : List Nat := 4 :: art7_646_lid13_uitgesloten) : List Nat :=
  [(2, (o.moment == .aangaan || o.moment == .onderricht) && o.vereiste.any (·.voldoet)), (3, o.inBeding && o.beschermtVrouw), (4, o.inBeding && o.voorkeur.any (·.voldoet)),
    (10, o.gedraging.vorm == some .indirect && o.rechtvaardiging.any (·.objectief))].filterMap
    fun (lid, geldt) => if geldt && !(o.gedraging.vorm == some .intimidatie && nietBijIntimidatie.contains lid) then some lid else none

/-- Art. 7:646 lid 1, met de begrippen en uitzonderingen van de andere leden: is het onderscheid verboden? -/
@[artikel "7:646" 1, artikel "7:646" 2, artikel "7:646" 3, artikel "7:646" 4, artikel "7:646" 6, artikel "7:646" 10]
def Onderscheidsgeval.verboden (o : Onderscheidsgeval) : Bool := o.doorWerkgever && o.moment != .anders && o.gedraging.vorm.isSome && o.uitzonderingen.isEmpty

/-- Art. 7:646 lid 11: een beding in strijd met lid 1 is nietig. -/
@[artikel "7:646" 11]
def Onderscheidsgeval.beding (o : Onderscheidsgeval) : Geldigheid := if o.inBeding && o.verboden then .nietig else .geldig

/-- Een vrouw krijgt om haar geslacht iets niet wat een man in dezelfde situatie wel krijgt. -/
def voorbeeldOnderscheid : Onderscheidsgedraging := .behandeling .geslacht true true

/-- **Zes gevallen, van aannemen tot ontslaan, en alleen door de werkgever.** Wat lid 1 niet noemt, valt buiten dit artikel. -/
theorem art7_646_lid1_gevallen (m : Onderscheidsmoment) : (Onderscheidsgeval.verboden { gedraging := voorbeeldOnderscheid, moment := m } = true ↔ m ≠ .anders) ∧
    Onderscheidsgeval.verboden { gedraging := voorbeeldOnderscheid, moment := m, doorWerkgever := false } = false ∧ Onderscheidsgeval.verboden { gedraging := .behandeling .geslacht true false, moment := m } = false := by
  cases m <;> decide

/-- **Een functie alleen voor een vrouw kan, maar alleen bij aannemen en opleiden.** Ontbreekt één eis van lid 2, of gaat het niet om opleiden voor een geestelijk ambt of een aangewezen activiteit, dan is het verboden. Voor loon of ontslag helpt lid 2 nooit. -/
theorem art7_646_lid2_beroepsvereiste : let o (m : Onderscheidsmoment) (b : Beroepsvereiste) : Onderscheidsgeval := { gedraging := voorbeeldOnderscheid, moment := m, vereiste := some b }
    (o .aangaan {}).verboden = false ∧ (o .onderricht {}).verboden = false ∧ (o .aangaan { activiteit := .opleidenGeestelijkAmbt }).verboden = false ∧
    (∀ m ∈ [Onderscheidsmoment.arbeidsvoorwaarden, .arbeidsomstandigheden, .bevordering, .opzegging], (o m {}).verboden = true) ∧
    (∀ b ∈ [({ kenmerkVanGeslacht := false } : Beroepsvereiste), { wegensAardOfContext := false }, { wezenlijk := false }, { bepalend := false }, { doelLegitiem := false }, { evenredig := false }, { activiteit := .andere }], (o .aangaan b).verboden = true) := by decide

/-- **Een beding dat zwangere vrouwen beschermt of achterstand van vrouwen wegwerkt, blijft geldig; zonder die reden is het nietig.** Voorrang moet wel in verhouding zijn. Buiten een beding helpen lid 3 en 4 niet (lezing 2). -/
theorem art7_646_lid3_lid4 (m : Onderscheidsmoment) (hm : m ≠ .anders) : let o : Onderscheidsgeval := { gedraging := voorbeeldOnderscheid, moment := m, inBeding := true }
    o.beding = .nietig ∧ { o with beschermtVrouw := true }.beding = .geldig ∧ { o with voorkeur := some {} }.beding = .geldig ∧
    (∀ v ∈ [({ beoogtVoorrangVrouwen := false } : Voorkeursbeding), { tegenNadelen := false }, { redelijkeVerhouding := false }], { o with voorkeur := some v }.beding = .nietig) ∧
    { o with inBeding := false, beschermtVrouw := true }.verboden = true ∧ { o with inBeding := false, voorkeur := some {} }.verboden = true ∧ { o with inBeding := false }.beding = .geldig := by
  cases m <;> first | exact absurd rfl hm | decide

/-- **Een neutrale regel die vooral vrouwen raakt, kan met een goede reden; openlijk onderscheid kan dat nooit.** Het doel moet legitiem zijn, en het middel passend én noodzakelijk. -/
theorem art7_646_lid10_alleenIndirect : let o (g : Onderscheidsgedraging) (r : Option Rechtvaardiging) : Onderscheidsgeval := { gedraging := g, moment := .arbeidsvoorwaarden, rechtvaardiging := r, inBeding := true }
    (o (.neutraleMaatstaf true) (some {})).beding = .geldig ∧ (o (.neutraleMaatstaf true) none).beding = .nietig ∧
    (∀ r ∈ [({ legitiemDoel := false } : Rechtvaardiging), { passend := false }, { noodzakelijk := false }], (o (.neutraleMaatstaf true) (some r)).beding = .nietig) ∧
    (∀ g ∈ [Onderscheidsgrond.geslacht, .zwangerschap, .bevalling, .moederschap], (o (.behandeling g true true) (some {})).beding = .nietig) ∧
    (o (.opdracht (.neutraleMaatstaf true)) (some {})).beding = .geldig ∧ (o (.neutraleMaatstaf false) none).beding = .geldig := by decide

/-- **Voor intimidatie bestaat geen goed argument.** Wat de werkgever ook aanvoert, in de zes gevallen van lid 1 blijft zij verboden. -/
theorem art7_646_lid13_geenUitzondering (o : Onderscheidsgeval) (hi : o.gedraging.vorm = some .intimidatie) : o.uitzonderingen = [] ∧ (o.verboden = true ↔ o.doorWerkgever = true ∧ o.moment ≠ .anders) := by
  have h : o.uitzonderingen = [] := by simp [Onderscheidsgeval.uitzonderingen, art7_646_lid13_uitgesloten, hi]
  exact ⟨h, by simp [Onderscheidsgeval.verboden, h, hi]⟩

/-- **Naar de letter laat lid 13 de voorrang van lid 4 ook bij intimidatie toe.** Lid 13 noemt lid 2 en 3, maar niet lid 4; art. 1a lid 5 van de Wet gelijke behandeling van mannen en vrouwen sluit het voorkeursbeleid wel uit. Alleen door lezing 3 blijft het verbod heel. -/
theorem art7_646_lid13_letterlijk : let o : Onderscheidsgeval := { gedraging := .seksueleIntimidatie true { gevolg := true }, moment := .aangaan, inBeding := true, beschermtVrouw := true, voorkeur := some {}, vereiste := some {}, rechtvaardiging := some {} }
    o.uitzonderingen art7_646_lid13_uitgesloten = [4] ∧ o.uitzonderingen = [] ∧ { o with gedraging := voorbeeldOnderscheid }.uitzonderingen = [2, 3, 4] ∧ { o with gedraging := .neutraleMaatstaf true }.uitzonderingen = [2, 3, 4, 10] := by decide

/-! ## Niet benadelen (art. 7:646 lid 9 en 14) -/

/-- Hoe de werknemer op intimidatie reageerde (art. 7:646 lid 9). -/
@[artikel "7:646" 9]
inductive Intimidatiereactie where
  /-- Hij wees het gedrag af. -/
  | afgewezen
  /-- Hij onderging het lijdzaam. -/
  | lijdzaamOndergaan
  /-- Hij ging erin mee zonder dat van een van beide sprake is. -/
  | anders
  deriving DecidableEq, Repr

/-- Is dit "het in de leden 7 en 8 bedoelde gedrag"? De opdracht daartoe is dat zelf niet; die staat alleen in lid 5 onder a. -/
@[artikel "7:646" 7, artikel "7:646" 8, artikel "7:646" 9]
def Onderscheidsgedraging.isGedragLid7Of8 : Onderscheidsgedraging → Bool
  | .opdracht _ => false
  | g => g.vorm == some .intimidatie

/-- Art. 7:646 lid 9: mag de werkgever de werknemer hierom niet benadelen? Het gedrag is dat van lid 7 of 8, van wie het ook komt. -/
@[artikel "7:646" 9]
def art7_646_lid9_verboden (gedrag : Onderscheidsgedraging) (wegens : Intimidatiereactie) (benadeeld : Bool) : Bool := benadeeld && gedrag.isGedragLid7Of8 && wegens != .anders

/-- **Nee zeggen tegen een handtastelijke chef mag je baan niet kosten, en zwijgen ook niet.** Gaat het niet om intimidatie, of alleen om de opdracht daartoe, dan geldt lid 9 niet. Die opdracht blijft wel verboden onderscheid (lid 5 onder a). -/
theorem art7_646_lid9_reactie (r : Intimidatiereactie) : let g : Onderscheidsgedraging := .seksueleIntimidatie true { gevolg := true }
    (art7_646_lid9_verboden g r true = true ↔ r = .afgewezen ∨ r = .lijdzaamOndergaan) ∧ art7_646_lid9_verboden g r false = false ∧ art7_646_lid9_verboden (.intimidatie true { doel := true } { doel := true }) .afgewezen true = true ∧
    art7_646_lid9_verboden voorbeeldOnderscheid r true = false ∧ art7_646_lid9_verboden (.opdracht g) r true = false ∧ Onderscheidsgeval.verboden { gedraging := .opdracht g, moment := .arbeidsomstandigheden } = true := by cases r <;> decide

/-- Art. 7:646 lid 14: geen benadeling omdat de werknemer "in of buiten rechte een beroep heeft gedaan op lid 1 of ter zake bijstand heeft verleend". Wat onderscheid en intimidatie is (lid 5 tot en met 8), hoort bij het verbod van lid 1, dus een beroep daarop is ook beschermd, net als een beroep op de nietigheid van lid 11, want die volgt uit strijd met lid 1 (lezing 4). -/
@[artikel "7:646" 14]
def art7_646_lid14 : Benadelingsverbod := ⟨some [1, 5, 6, 7, 8, 11], [.beroep, .bijstand]⟩

/-- **Wie zich tegen seksuele intimidatie verweert met een beroep op het verbod, zegt dat een beding nietig is, of een collega daarbij bijstaat, mag daar geen nadeel van hebben.** Een beroep op een ander lid, zoals een uitzondering of het vermoeden van lid 12, noemt lid 14 niet. -/
theorem art7_646_lid14_intimidatie (r : Bool) : (∀ w ∈ [Opkomwijze.beroep, .bijstand], ∀ lid ∈ [1, 5, 6, 7, 8, 11], art7_646_lid14.overtreden true [⟨w, lid, r⟩] = true) ∧ art7_646_lid14.overtreden true [⟨.klacht, 6, r⟩] = false ∧ art7_646_lid14.overtreden true [⟨.beroep, 12, r⟩] = false := by cases r <;> decide

/-! ## De bewijslast (art. 7:646 lid 12) -/

section
open WetboekVanBurgerlijkeRechtsvordering (Procespartij Stelling art150_bewijslast art150_wintOpDitPunt)

/-- De andere kant van het geding. -/
@[artikel "7:646" 12]
def wederpartijInRechte : Procespartij → Procespartij
  | .eiser => .gedaagde
  | .gedaagde => .eiser

/-- Art. 7:646 lid 12: is er een vermoeden van onderscheid? Van elk aangevoerd feit, met de vraag of het "dat onderscheid kunnen doen vermoeden" (oordeel), is er een dat vaststaat (lezing 5). Feiten die alleen samen iets doen vermoeden, zijn één stelling. -/
@[artikel "7:646" 12]
def art7_646_lid12_vermoeden (feiten : List (Stelling × Bool)) : Bool := feiten.any fun (feit, doetVermoeden) => feit.staatVast && doetVermoeden

/-- Art. 7:646 lid 12 met art. 150 Rv: wie moet bewijzen? `benadeelde`: degene die meent dat te zijnen nadeel onderscheid is gemaakt, als eiser of als gedaagde. -/
@[artikel "7:646" 12]
def art7_646_lid12_bewijslast (benadeelde : Procespartij) (feiten : List (Stelling × Bool)) : Procespartij :=
  art150_bewijslast benadeelde (if art7_646_lid12_vermoeden feiten then some (wederpartijInRechte benadeelde) else none)

/-- Art. 7:646 lid 12: gaat de rechter uit van handelen in strijd met dit artikel? `strijd`: de stelling dat in strijd is gehandeld. `tegendeelBewezen`: de wederpartij bewijst "dat niet in strijd met dit artikel is gehandeld"; dat kan ook met een uitzondering, zoals lid 10. -/
@[artikel "7:646" 12]
def art7_646_lid12_uitkomst (benadeelde : Procespartij) (feiten : List (Stelling × Bool)) (strijd : Stelling) (tegendeelBewezen : Bool) : Bool :=
  if art7_646_lid12_bewijslast benadeelde feiten = benadeelde then strijd.staatVast else !tegendeelBewezen

/-- **Een begin van bewijs is genoeg om de werkgever aan het werk te zetten.** Blijft alles betwist, dan verliest de werknemer zonder vermoeden (art. 150 Rv); met een vermoeden wint hij, tenzij de werkgever het tegendeel bewijst. Een feit dat zelf betwist en onbewezen is, of dat niets doet vermoeden, helpt niet. -/
theorem art7_646_lid12_omkering (p : Procespartij) : let betwist : Stelling := { inGeding := true, voldoendeBetwist := true }; let vast : Stelling := { betwist with bewezen := true }
    art7_646_lid12_bewijslast p [(vast, true)] = wederpartijInRechte p ∧ art7_646_lid12_bewijslast p [(betwist, true), (vast, false)] = p ∧ art7_646_lid12_uitkomst p [(vast, true)] betwist false = true ∧ art7_646_lid12_uitkomst p [(vast, true)] betwist true = false ∧
    art7_646_lid12_uitkomst p [] betwist false = false ∧ art7_646_lid12_uitkomst p [] vast false = true := by cases p <;> decide

/-- **Zolang er geen tegenbewijs is, is de uitkomst die van art. 150 Rv** met de omgekeerde bewijslast. -/
theorem art7_646_lid12_met150 (p : Procespartij) (f : List (Stelling × Bool)) (s : Stelling) : art7_646_lid12_uitkomst p f s false = art150_wintOpDitPunt s (art7_646_lid12_bewijslast p f) p := by
  simp [art7_646_lid12_uitkomst, art150_wintOpDitPunt]

end

/-! ## Deeltijd en tijdelijk werk (art. 7:648 en 7:649) -/

/-- Het verschil tussen werknemers waarop het onderscheid berust. -/
@[artikel "7:648" 1, artikel "7:649" 1]
inductive Werknemersverschil where
  | arbeidsduur
  /-- "het al dan niet tijdelijke karakter van de arbeidsovereenkomst" -/
  | tijdelijkKarakter
  | ander
  deriving DecidableEq, Repr

/-- Waarin het onderscheid tussen werknemers zit (lezing 6). -/
@[artikel "7:648" 1, artikel "7:649" 1]
inductive Onderscheidspunt where
  /-- Een voorwaarde waaronder de overeenkomst wordt aangegaan, voortgezet of opgezegd, maar die geen arbeidsvoorwaarde is. -/
  | bijAangaan | bijVoortzetten | bijOpzeggen
  /-- Een arbeidsvoorwaarde, zoals loon of vakantie. -/
  | arbeidsvoorwaarde
  | anders
  deriving DecidableEq, Repr

/-- Onderscheid tussen werknemers van dezelfde werkgever. -/
@[artikel "7:648" 1, artikel "7:649" 1]
structure Werknemersonderscheid where
  verschil : Werknemersverschil
  punt : Onderscheidspunt := .arbeidsvoorwaarde
  /-- Open norm; de tekst geeft hier geen eisen, anders dan art. 7:646 lid 10. -/
  objectiefGerechtvaardigd : Bool := false
  inBeding : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:648 lid 1: gaat het om onderscheid "op grond van een verschil in arbeidsduur in de voorwaarden waaronder een arbeidsovereenkomst wordt aangegaan, voortgezet dan wel opgezegd"? -/
@[artikel "7:648" 1]
def Werknemersonderscheid.naarArbeidsduur (w : Werknemersonderscheid) : Bool := w.verschil == .arbeidsduur && w.punt != .anders

/-- Art. 7:648 lid 1: is het verboden? -/
@[artikel "7:648" 1]
def art7_648_lid1_verboden (w : Werknemersonderscheid) : Bool := w.naarArbeidsduur && !w.objectiefGerechtvaardigd

/-- Art. 7:648 lid 2: een beding in strijd met lid 1 is nietig. -/
@[artikel "7:648" 2]
def art7_648_lid2_beding (w : Werknemersonderscheid) : Geldigheid := if w.inBeding && art7_648_lid1_verboden w then .nietig else .geldig

/-- Art. 7:649 lid 5: gelden lid 1 tot en met 4 voor deze overeenkomst? Niet voor "een uitzendovereenkomst als bedoeld in artikel 690". `ter`: hoe de werknemer bij een derde wordt geplaatst; `none`: hij werkt bij de werkgever zelf. -/
@[artikel "7:649" 5]
def art7_649_lid5_geldt (c : Contract) (ter : Option Terbeschikkingstelling) : Bool := !ter.any (art7_690_uitzendovereenkomst c)

/-- Art. 7:649 lid 1 en 5: gaat het om onderscheid "in de arbeidsvoorwaarden op grond van het al dan niet tijdelijke karakter", bij een overeenkomst waarvoor dit artikel geldt? Opzeggen omdat iemand tijdelijk werkt, hoort daarbij (lezing 6 en art. 7:681 lid 1 onder c). -/
@[artikel "7:649" 1, artikel "7:649" 5]
def Werknemersonderscheid.naarTijdelijkheid (w : Werknemersonderscheid) (c : Contract) (ter : Option Terbeschikkingstelling) : Bool :=
  w.verschil == .tijdelijkKarakter && (w.punt == .arbeidsvoorwaarde || w.punt == .bijOpzeggen) && art7_649_lid5_geldt c ter

/-- Art. 7:649 lid 1: is het verboden? -/
@[artikel "7:649" 1, artikel "7:649" 5]
def art7_649_lid1_verboden (w : Werknemersonderscheid) (c : Contract) (ter : Option Terbeschikkingstelling) : Bool := w.naarTijdelijkheid c ter && !w.objectiefGerechtvaardigd

/-- Art. 7:649 lid 2: een beding in strijd met lid 1 is nietig. -/
@[artikel "7:649" 2]
def art7_649_lid2_beding (w : Werknemersonderscheid) (c : Contract) (ter : Option Terbeschikkingstelling) : Geldigheid := if w.inBeding && art7_649_lid1_verboden w c ter then .nietig else .geldig

/-- Een tijdelijke arbeidsovereenkomst tegen loon. -/
def voorbeeldTijdelijk : Contract := ⟨.werk .dienst true .bepaald, .geld⟩

/-- **Een deeltijder krijgt dezelfde voorwaarden, bij het begin, tijdens het werk en bij het ontslag, tenzij er een goede reden is.** Voor een tijdelijke werknemer geldt dat voor de arbeidsvoorwaarden en het ontslag, niet voor het aangaan en voortzetten. Het ene artikel helpt niet bij het andere verschil. -/
theorem art7_648_naast_649 (p : Onderscheidspunt) (b : Bool) : let w (v : Werknemersverschil) (o : Bool) : Werknemersonderscheid := { verschil := v, punt := p, objectiefGerechtvaardigd := o, inBeding := b }
    (art7_648_lid1_verboden (w .arbeidsduur false) = true ↔ p ≠ .anders) ∧ (art7_649_lid1_verboden (w .tijdelijkKarakter false) voorbeeldTijdelijk none = true ↔ p = .arbeidsvoorwaarde ∨ p = .bijOpzeggen) ∧
    (∀ v ∈ [Werknemersverschil.tijdelijkKarakter, .ander], art7_648_lid1_verboden (w v false) = false) ∧ (∀ v ∈ [Werknemersverschil.arbeidsduur, .ander], art7_649_lid1_verboden (w v false) voorbeeldTijdelijk none = false) ∧
    (∀ v ∈ [Werknemersverschil.arbeidsduur, .tijdelijkKarakter, .ander], art7_648_lid1_verboden (w v true) = false ∧ art7_649_lid1_verboden (w v true) voorbeeldTijdelijk none = false) ∧
    (art7_648_lid2_beding (w .arbeidsduur false) = .nietig ↔ b = true ∧ p ≠ .anders) ∧ (art7_649_lid2_beding (w .tijdelijkKarakter false) voorbeeldTijdelijk none = .nietig ↔ b = true ∧ (p = .arbeidsvoorwaarde ∨ p = .bijOpzeggen)) := by
  cases p <;> cases b <;> decide

/-- **Een uitzendkracht kan zich niet op art. 7:649 beroepen, maar als deeltijder wel op art. 7:648.** Ontbreekt iets van art. 7:690, zoals leiding door de derde, dan geldt art. 7:649 gewoon. -/
theorem art7_649_lid5_uitzendkracht : let w : Werknemersonderscheid := { verschil := .tijdelijkKarakter, inBeding := true }; let uitzend : Terbeschikkingstelling := ⟨true, true, true⟩
    art7_649_lid2_beding w voorbeeldTijdelijk (some uitzend) = .geldig ∧ art7_648_lid2_beding { w with verschil := .arbeidsduur } = .nietig ∧
    (∀ t ∈ [({ uitzend with inKaderBedrijf := false } : Terbeschikkingstelling), { uitzend with opdrachtVanDerde := false }, { uitzend with leidingDerde := false }], art7_649_lid2_beding w voorbeeldTijdelijk (some t) = .nietig) := by decide

/-! ## Het College voor de rechten van de mens (art. 7:648 lid 3 en 7:649 lid 3) -/

/-- Waarom het College een onderzoek begint (art. 10 lid 1 en 2 van de Wet College voor de rechten van de mens, "van overeenkomstige toepassing"). -/
@[artikel "7:648" 3, artikel "7:649" 3]
inductive Collegeaanleiding where
  /-- Lid 1 onder a. `doorBevoegde`: een verzoeker van art. 10 lid 2, zoals wie meent dat onderscheid te zijnen nadele is gemaakt, de werkgever zelf of de ondernemingsraad. -/
  | verzoek (schriftelijk doorBevoegde : Bool)
  /-- Lid 1 onder b: uit eigen beweging, als het onderscheid "stelselmatig" wordt gemaakt. -/
  | eigenBeweging (stelselmatig : Bool)
  deriving DecidableEq, Repr

/-- De artikelen van de Wet College voor de rechten van de mens die van overeenkomstige toepassing zijn. -/
@[artikel "7:648" 3, artikel "7:649" 3]
def overeenkomstigeCollegeartikelen : List String := ["10", "11", "12", "13", "22", "23"]

/-- Kan deze aanleiding tot een onderzoek leiden? Dat volgt uit art. 10, dat van overeenkomstige toepassing is. -/
@[artikel "7:648" 3, artikel "7:649" 3]
def Collegeaanleiding.volstaat (a : Collegeaanleiding) : Bool := overeenkomstigeCollegeartikelen.contains "10" && match a with
  | .verzoek schriftelijk doorBevoegde => schriftelijk && doorBevoegde
  | .eigenBeweging stelselmatig => stelselmatig

vereist WetCollegeVoorDeRechtenVanDeMens art "1" lid 1 voor overeenkomstigeCollegeartikelen omdat "art. 7:648 lid 3 en 7:649 lid 3: het College"
vereist WetCollegeVoorDeRechtenVanDeMens art "10" lid 1 voor Collegeaanleiding.volstaat omdat "art. 7:648 lid 3 en 7:649 lid 3: op verzoek of uit eigen beweging"
vereist WetCollegeVoorDeRechtenVanDeMens art "10" lid 2 voor Collegeaanleiding.volstaat omdat "art. 7:648 lid 3 en 7:649 lid 3: wie het verzoek kan doen"
vereist WetCollegeVoorDeRechtenVanDeMens art "11" voor overeenkomstigeCollegeartikelen omdat "art. 7:648 lid 3 en 7:649 lid 3: het oordeel"
vereist WetCollegeVoorDeRechtenVanDeMens art "12" voor overeenkomstigeCollegeartikelen omdat "art. 7:648 lid 3 en 7:649 lid 3: wanneer er geen onderzoek komt"
vereist WetCollegeVoorDeRechtenVanDeMens art "13" voor overeenkomstigeCollegeartikelen omdat "art. 7:648 lid 3 en 7:649 lid 3: de vordering van het College in rechte"
vereist WetCollegeVoorDeRechtenVanDeMens art "22" voor overeenkomstigeCollegeartikelen omdat "art. 7:648 lid 3 en 7:649 lid 3: het rapport"
vereist WetCollegeVoorDeRechtenVanDeMens art "23" voor overeenkomstigeCollegeartikelen omdat "art. 7:648 lid 3 en 7:649 lid 3: het verslag aan de Staten-Generaal"

/-- Art. 7:648 lid 3: kan het College dit onderzoeken? Het onderzoekt "of een onderscheid is of wordt gemaakt als bedoeld in lid 1"; of daar een goede reden voor is, blijkt pas uit het onderzoek. -/
@[artikel "7:648" 3]
def art7_648_lid3_kanOnderzoeken (w : Werknemersonderscheid) (a : Collegeaanleiding) : Bool := w.naarArbeidsduur && a.volstaat

/-- Art. 7:649 lid 3 en 5: hetzelfde voor tijdelijk werk, maar niet bij een uitzendovereenkomst. -/
@[artikel "7:649" 3, artikel "7:649" 5]
def art7_649_lid3_kanOnderzoeken (w : Werknemersonderscheid) (c : Contract) (ter : Option Terbeschikkingstelling) (a : Collegeaanleiding) : Bool := w.naarTijdelijkheid c ter && a.volstaat

/-- **Een deeltijder of tijdelijke werknemer kan het College een oordeel vragen, ook als de werkgever zegt een goede reden te hebben.** Het verzoek moet schriftelijk zijn; zelf begint het College alleen bij stelselmatig onderscheid. Voor een uitzendkracht valt deze weg bij tijdelijkheid weg. -/
theorem art7_648_649_lid3_college (r : Bool) : let deeltijd : Werknemersonderscheid := { verschil := .arbeidsduur, objectiefGerechtvaardigd := r }; let tijdelijk : Werknemersonderscheid := { verschil := .tijdelijkKarakter, objectiefGerechtvaardigd := r }
    (∀ a ∈ [Collegeaanleiding.verzoek true true, .eigenBeweging true], art7_648_lid3_kanOnderzoeken deeltijd a = true ∧ art7_648_lid3_kanOnderzoeken tijdelijk a = false ∧ art7_649_lid3_kanOnderzoeken tijdelijk voorbeeldTijdelijk none a = true ∧
      art7_649_lid3_kanOnderzoeken tijdelijk voorbeeldTijdelijk (some ⟨true, true, true⟩) a = false) ∧
    (∀ a ∈ [Collegeaanleiding.verzoek false true, .verzoek true false, .eigenBeweging false], art7_648_lid3_kanOnderzoeken deeltijd a = false ∧ art7_649_lid3_kanOnderzoeken tijdelijk voorbeeldTijdelijk none a = false) := by cases r <;> decide

/-! ## Opkomen voor gelijke behandeling (art. 7:646 lid 14, 7:648 lid 4 en 7:649 lid 4) -/

/-- Art. 7:648 lid 4: geen benadeling omdat de werknemer "in of buiten rechte een beroep heeft gedaan op het bepaalde in lid 1 of terzake bijstand heeft verleend". -/
@[artikel "7:648" 4]
def art7_648_lid4 : Benadelingsverbod := ⟨some [1], [.beroep, .bijstand]⟩

/-- Art. 7:649 lid 4 en 5: dezelfde woorden, maar niet bij een uitzendovereenkomst: dan beschermt dit lid niets. -/
@[artikel "7:649" 4, artikel "7:649" 5]
def art7_649_lid4 (c : Contract) (ter : Option Terbeschikkingstelling) : Benadelingsverbod := ⟨some [1], if art7_649_lid5_geldt c ter then [.beroep, .bijstand] else []⟩

/-- **Wie gelijke behandeling eist, of een collega daarbij helpt, mag daar geen nadeel van hebben, ook buiten de rechter om.** De klacht staat hier niet apart, anders dan bij scholing (art. 7:611a lid 5). Bij een uitzendovereenkomst beschermt art. 7:649 niet. -/
theorem gelijkeBehandeling_benadeling (r : Bool) : (∀ v ∈ [art7_646_lid14, art7_648_lid4, art7_649_lid4 voorbeeldTijdelijk none], v.overtreden true [⟨.beroep, 1, r⟩] = true ∧ v.overtreden true [⟨.bijstand, 1, r⟩] = true ∧ v.overtreden true [⟨.klacht, 1, r⟩] = false ∧
      v.overtreden true [⟨.beroep, 3, r⟩] = false ∧ v.overtreden false [⟨.beroep, 1, r⟩] = false) ∧
    art7_611a_lid5.overtreden true [⟨.klacht, 2, r⟩] = true ∧ (art7_649_lid4 voorbeeldTijdelijk (some ⟨true, true, true⟩)).overtreden true [⟨.beroep, 1, r⟩] = false := by cases r <;> decide

end Wetgeving.BurgerlijkWetboek
