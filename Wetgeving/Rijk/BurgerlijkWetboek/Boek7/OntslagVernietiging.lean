import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidGelijkeBehandeling
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidOntbinding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.OntslagStaandeVoet
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Transitievergoeding

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 9: wat de werknemer tegen een ontslag kan doen (art. 7:681, 7:682, 7:682a en 7:684)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Art. 7:681 gaat over een opzegging die niet had gemogen: de rechter kan haar vernietigen of een billijke vergoeding toekennen. Art. 7:682 gaat over een opzegging die op zichzelf geldt, maar waarvoor geen goede grond was: de rechter kan de werkgever veroordelen tot herstel, of een vergoeding toekennen.
Binnen welke tijd de werknemer moet komen, staat in art. 7:686a lid 4 (`OntslagProcedure.lean`), en hoger beroep in art. 7:683 (`OntslagHogerBeroep.lean`). Een vernietiging bij een contract dat niet tussentijds kan worden opgezegd, staat ook in art. 7:677 lid 4 (`OntslagStaandeVoet.lean`).

**Lezingen.**
1. *Vernietigen of vergoeden (7:681 lid 1, 7:682 en 7:683 lid 3).* De rechter kiest een van beide, uit wat de werknemer vraagt (`Ontslagverzoek.uitspraakMogelijk`). De vergoeding van art. 7:682 lid 7 staat daar los van en moet apart worden gevraagd.
2. *Een opzegging die wordt geacht niet te hebben plaatsgevonden (7:671 lid 4).* Daar valt niets te vernietigen of te herstellen.
3. *In strijd met artikel 670 (7:681 lid 1 onder b).* Ook de toepassing van art. 7:670a telt mee: een verbod dat daardoor niet geldt, is niet geschonden. Zegt een andere wet zelf dat de opzegging nietig is, zoals art. 3 lid 13 Wet medezeggenschap op scholen, dan is zij dat zonder verzoek; de werknemer kan dan ook om een vergoeding vragen.
4. *Binnen 26 weken (7:681 lid 1 onder d en e, 7:682 lid 4 en 5).* Van de dag van de opzegging of van de beschikking, die dag inbegrepen, tot en met 182 dagen later. De Algemene termijnenwet verlengt dit niet: het is langer dan twaalf weken. Andere lezing: tellen vanaf het einde van de overeenkomst.
5. *In strijd met lid 1 (7:682 lid 1 onder b).* Lid 1 onder a noemt onderdeel a en b, lid 1 onder b alleen onderdeel a. Dat verschil betekent alleen iets als "artikel 669, lid 1" hier op herplaatsing ziet. Was de werknemer niet langdurig ziek en mislukt herstel door de werkgever, dan geeft onderdeel b geen vergoeding.
   Andere lezing: lid 1 eist ook een redelijke grond, zodat elke schending van lid 3 ook een schending van lid 1 is.
6. *Voorzieningen (7:682 lid 6).* Zij zijn nodig als er een onderbreking is, dus als de overeenkomst later wordt hersteld dan op de dag na haar einde. Eerder dan het einde kan niet.
7. *Langer dan vijf jaren (7:684).* Een contract van precies vijf jaar valt er niet onder, en een project zonder einddatum ook niet. De zes maanden zijn de termijn; tegen welke dag, zegt art. 7:672 lid 1. Andere lezing: na zes maanden eindigt de overeenkomst op de dag zelf.
8. *Te vroeg weg na vijf jaar (7:684 met 7:672 lid 11 en 7:677 lid 4).* Na vijf jaar kan de werknemer het contract tussentijds opzeggen. Houdt hij de zes maanden niet aan, dan is dat geen opzegging in strijd met art. 7:677, maar een opzegging tegen een te vroege dag: hij betaalt het loon tot de dag waarop hij wel weg kon. Zo leest `OntslagStaandeVoet.lean` ook art. 7:675.
   Meer dan art. 7:677 lid 4 hem laat betalen, wordt het nooit. Andere lezing: wie art. 7:684 niet precies volgt, betaalt het loon tot het einde van het contract.
   Beperking: een einde op de dag waartegen de werknemer zelf opzegt, geldt als het gevolg van zijn eigen opzegging. Had de werkgever al tegen precies die dag opgezegd, dan stond het einde wel vast en is er niet te vroeg opgezegd; dat geval is hier niet te onderscheiden.
9. *In strijd met artikel 669 (7:682 lid 2 en 3).* Wie terecht op staande voet opzegt, doet dat op grond van art. 7:677 lid 1 en heeft art. 7:669 niet nodig. Instemming van de werknemer neemt de eis van een redelijke grond niet weg: art. 7:682 lid 2 en 3 kijken alleen naar wat voor werknemer het is. Andere lezing: wie instemde, kan geen herstel vragen.

10. *De bestuurder (7:682 en 7:683).* Boek 2 verbiedt de rechter om herstel van de arbeidsovereenkomst van de bestuurder van een vereniging, coöperatie, onderlinge waarborgmaatschappij, nv, bv of stichting uit te spreken. Dat gaat voor, ook als hij met toestemming is ontslagen. Een billijke vergoeding blijft mogelijk waar de wet haar geeft. Voor de bestuurder van een buitenlandse rechtspersoon geldt Boek 2 niet.
    Vernietigen (7:681) noemt Boek 2 niet, dus een bestuurder die in strijd met een opzegverbod is ontslagen, kan dat vragen. Andere lezing: ook vernietigen is dan uitgesloten.
11. *Onderscheid (7:681 lid 1 onder c).* De opzegging zelf is het onderscheid, dus gaat het bij art. 7:646 om "de opzegging" en bij art. 7:648 om de voorwaarden bij het opzeggen. Art. 7:649 gaat over de arbeidsvoorwaarden. Omdat art. 7:681 spreekt van een opzegging "in strijd met artikel … 649", hoort opzeggen omdat iemand tijdelijk werkt daarbij; anders had die verwijzing geen betekenis. Dat is ook lezing 6 van `ArbeidGelijkeBehandeling.lean`, die deze regel gebruikt. Andere lezing: opzeggen valt er niet onder, en dan is een opzegging nooit in strijd met art. 7:649.
    Steeds moet de opzegging zelf het verboden onderscheid zijn. Dat de werkgever een tijdelijke werknemer ook een bonus onthield, maakt een ontslag om een andere reden niet vernietigbaar.
    Een beroep op art. 7:646, 7:648 of 7:649 is ruimer beschermd dan in die artikelen zelf: art. 7:681 noemt het hele artikel, niet alleen lid 1. Een uitzendkracht is bij art. 7:649 niet beschermd (lid 5). Andere lezing: wel, want art. 7:681 maakt die uitzondering niet.
12. *De looneis (7:680a).* Die steunt op de vernietigbaarheid als de opzegging kan worden vernietigd, op grond van art. 7:681 of van art. 7:677 lid 4. Is zij al nietig of heeft zij nooit plaatsgevonden, dan valt er niets te vernietigen en kan de rechter niet matigen.

**Invoer.** De oordelen van de rechter. Of een opzegging in strijd is met een ander verbod op onderscheid, zoals art. 5 Algemene wet gelijke behandeling. De ministeriële regels van art. 7:682a: de Ontslagregeling staat niet in Lean; hier staat alleen waar zij op aangrijpen.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Een ander doet het werk (art. 7:681 lid 1 onder d en e, 7:682 lid 4 en 5 en 7:682a) -/

/-- Hoe nieuw werk zich verhoudt tot wat de werknemer deed. -/
@[artikel "7:681" 1, artikel "7:682" 4, artikel "7:682" 5]
inductive Werkgelijkheid where
  | dezelfde
  /-- "vergelijkbare werkzaamheden": dat telt alleen bij een uitzendwerkgever. -/
  | vergelijkbaar
  | anders
  deriving DecidableEq, Repr

/-- Wat de ministeriële regeling van art. 7:682a voor dit geval bepaalt. Zij "kunnen" worden gesteld; zonder regels verandert er niets. -/
@[artikel "7:682a"]
structure Wederindienstregels where
  /-- a: deze ander valt "mede onder de werkgever". -/
  medeWerkgever : Bool := false
  /-- b: in dit geval zijn de bepalingen "niet van toepassing". -/
  uitgezonderd : Bool := false
  /-- c: volgens de volgorde kwam een andere voormalige werknemer eerst aan de beurt, en die kreeg het werk. -/
  anderGingVoor : Bool := false
  deriving DecidableEq, Repr

/-- Werk dat na een reorganisatie toch weer door iemand moet worden gedaan. -/
@[artikel "7:681" 1, artikel "7:682" 4, artikel "7:682" 5]
structure Herbezetting where
  /-- De dag waarop een ander het werk doet; bij een uitzendwerkgever de dag waarop de vacature ontstaat. -/
  op : Dag
  werk : Werkgelijkheid := .dezelfde
  /-- Het is de werkgever zelf bij wie dit gebeurt. -/
  bijWerkgever : Bool := true
  /-- De voormalige werknemer is in de gelegenheid gesteld het werk te hervatten, of bij een uitzendwerkgever om te worden voorgedragen. -/
  gelegenheid : Bool := false
  /-- Dat was "op de bij de werkgever gebruikelijke voorwaarden". -/
  gebruikelijkeVoorwaarden : Bool := true
  regels : Wederindienstregels := {}
  deriving DecidableEq, Repr

/-- De laatste dag "binnen 26 weken na" dag `vanaf`. -/
@[artikel "7:681" 1, artikel "7:682" 4, artikel "7:682" 5, artikel "7:686a" 4]
def zesentwintigWekenTot (vanaf : Dag) : Dag := vanaf + weken 26

/-- Art. 7:681 lid 1 onder d en e en 7:682 lid 4 en 5: had de voormalige werknemer dit werk moeten krijgen? `uitzend`: het is "een werkgever als bedoeld in artikel 690". `vanaf`: de dag van de opzegging of de datum van de ontbindingsbeschikking. Alleen na een einde op grond a. -/
@[artikel "7:681" 1, artikel "7:682" 4, artikel "7:682" 5, artikel "7:682a"]
def Herbezetting.gepasseerd (h : Herbezetting) (uitzend : Bool) (grond : Option RedelijkeOntslaggrond) (vanaf : Dag) : Bool :=
  grond == some .a && decide (vanaf ≤ h.op) && decide (h.op ≤ zesentwintigWekenTot vanaf) && (h.bijWerkgever || h.regels.medeWerkgever) && !h.regels.uitgezonderd && !h.regels.anderGingVoor &&
    if uitzend then h.werk != .anders && !h.gelegenheid else h.werk == .dezelfde && !(h.gelegenheid && h.gebruikelijkeVoorwaarden)

/-- **Wie om een reorganisatie wordt ontslagen, heeft 26 weken lang voorrang op zijn oude werk.** Een dag later niet meer, en na een ontslag om iets anders nooit. Een aanbod tegen slechtere voorwaarden is geen aanbod. -/
theorem Herbezetting.termijn (v : Dag) (u : Bool) (grond : RedelijkeOntslaggrond) (hg : grond ≠ .a) : let h (op : Dag) : Herbezetting := { op := op }; let g := some RedelijkeOntslaggrond.a
    (h v).gepasseerd u g v = true ∧ (h (v + 182)).gepasseerd u g v = true ∧ (h (v + 183)).gepasseerd u g v = false ∧ (h v).gepasseerd u g (v + 1) = false ∧ (h v).gepasseerd u (some grond) v = false ∧ (h v).gepasseerd u none v = false ∧
    { h v with gelegenheid := true }.gepasseerd u g v = false ∧ { h v with gelegenheid := true, gebruikelijkeVoorwaarden := false }.gepasseerd false g v = true := by
  have a : ¬ v + 1 ≤ v := Nat.not_succ_le_self v
  cases u <;> simp [Herbezetting.gepasseerd, zesentwintigWekenTot, weken, hg, a]

/-- **Een uitzendbureau moet zijn oude uitzendkracht ook voor vergelijkbaar werk voordragen, een gewone werkgever hoeft alleen hetzelfde werk aan te bieden.** -/
theorem Herbezetting.uitzend (v : Dag) : let t (w : Werkgelijkheid) (u : Bool) := ({ op := v, werk := w } : Herbezetting).gepasseerd u (some .a) v
    [Werkgelijkheid.dezelfde, .vergelijkbaar, .anders].map (t · true) = [true, true, false] ∧ [Werkgelijkheid.dezelfde, .vergelijkbaar, .anders].map (t · false) = [true, false, false] := by
  simp [Herbezetting.gepasseerd, zesentwintigWekenTot]

/-- **De Minister kan deze voorrang verruimen en beperken**: ook een zusterbedrijf kan als werkgever gelden, er kunnen uitzonderingen zijn, en er kan een volgorde zijn als er meer ontslagen dan plaatsen zijn. Zonder regels telt alleen de werkgever zelf. -/
theorem art7_682a_regels (v : Dag) (u : Bool) : let p (bij : Bool) (r : Wederindienstregels) := ({ op := v, bijWerkgever := bij, regels := r } : Herbezetting).gepasseerd u (some .a) v
    p true {} = true ∧ p false {} = false ∧ p false { medeWerkgever := true } = true ∧ p true { uitgezonderd := true } = false ∧ p true { anderGingVoor := true } = false := by
  cases u <;> simp [Herbezetting.gepasseerd, zesentwintigWekenTot]

/-! ## Vernietigen of een billijke vergoeding (art. 7:681) -/

/-- Een verbod op onderscheid waarop iemand zich kan beroepen. -/
@[artikel "7:681" 1]
inductive Onderscheidsverbod where
  | bw646
  | bw648
  | bw649
  /-- "enig ander verbod op onderscheid", zoals art. 5 Algemene wet gelijke behandeling. -/
  | ander
  deriving DecidableEq, Repr

/-- Waarom een opzegging met een verbod op onderscheid botst (art. 7:681 lid 1 onder c). -/
@[artikel "7:681" 1]
inductive Onderscheidsopzegging where
  /-- De opzegging is onderscheid als bedoeld in art. 7:646, met wat de werkgever ter rechtvaardiging aanvoert (lid 10). -/
  | geslacht (gedraging : Onderscheidsgedraging) (rechtvaardiging : Option Rechtvaardiging)
  /-- Opgezegd omdat de werknemer (seksuele) intimidatie afwees of lijdzaam onderging (art. 7:646 lid 9). -/
  | intimidatie (gedrag : Onderscheidsgedraging) (wegens : Intimidatiereactie)
  /-- De opzegging is onderscheid naar arbeidsduur (art. 7:648). -/
  | arbeidsduur (objectiefGerechtvaardigd : Bool)
  /-- De opzegging zelf is onderscheid wegens het al dan niet tijdelijke karakter (art. 7:649, lezing 11). -/
  | tijdelijk (objectiefGerechtvaardigd : Bool)
  /-- Een ander verbod op onderscheid. `inStrijd`: de opzegging is er in strijd mee. -/
  | ander (inStrijd : Bool)
  /-- Opgezegd omdat de werknemer "in of buiten rechte een beroep heeft gedaan op" zo'n verbod "of … ter zake bijstand heeft verleend". -/
  | opgekomen (verbod : Onderscheidsverbod) (wegens : Opkomen)
  deriving Repr

vereist AlgemeneWetGelijkeBehandeling art "5" lid 1 voor Onderscheidsopzegging omdat "art. 7:681 lid 1 onder c: geen onderscheid bij het beëindigen van een arbeidsverhouding"
vereist AlgemeneWetGelijkeBehandeling art "8" voor Onderscheidsopzegging omdat "verklaart art. 7:681 van overeenkomstige toepassing"

/-- Art. 7:681 lid 1 onder c: is deze opzegging verboden? `c` en `ter`: het contract en de plaatsing bij een derde, voor art. 7:649 lid 5. -/
@[artikel "7:681" 1, artikel "7:646" 1, artikel "7:646" 9, artikel "7:648" 1, artikel "7:649" 1, artikel "7:649" 5]
def Onderscheidsopzegging.verboden (o : Onderscheidsopzegging) (c : Contract) (ter : Option Terbeschikkingstelling) : Bool := match o with
  | .geslacht g rv => Onderscheidsgeval.verboden { gedraging := g, moment := .opzegging, rechtvaardiging := rv }
  | .intimidatie g wegens => art7_646_lid9_verboden g wegens true
  | .arbeidsduur goed => art7_648_lid1_verboden { verschil := .arbeidsduur, punt := .bijOpzeggen, objectiefGerechtvaardigd := goed }
  | .tijdelijk goed => art7_649_lid1_verboden { verschil := .tijdelijkKarakter, punt := .bijOpzeggen, objectiefGerechtvaardigd := goed } c ter
  | .ander inStrijd => inStrijd
  | .opgekomen v wegens => (wegens.wijze == .beroep || wegens.wijze == .bijstand) && (v != .bw649 || art7_649_lid5_geldt c ter)

/-- De onderdelen van art. 7:681 lid 1. -/
@[artikel "7:681" 1]
inductive Vernietigingsonderdeel where
  /-- a: in strijd met art. 7:671. -/
  | a
  /-- b: in strijd met een opzegverbod. -/
  | b
  /-- c: in strijd met een verbod op onderscheid. -/
  | c
  /-- d: een ander doet het werk. -/
  | d
  /-- e: de uitzendkracht is niet voorgedragen. -/
  | e
  deriving DecidableEq, Repr

/-- Een opzegging door de werkgever, met alles wat art. 7:681 wil weten. -/
@[artikel "7:681" 1]
structure Vernietigingsgeval where
  opzegging : Werkgeversopzegging
  feiten : Opzegfeiten := {}
  /-- Onderdeel c: waarom zij met een verbod op onderscheid botst. -/
  onderscheid : List Onderscheidsopzegging := []
  /-- Het contract, om te zien of het een uitzendovereenkomst is. -/
  contract : Contract := ⟨.werk .dienst true .onbepaald, .geld⟩
  /-- Hoe de werknemer bij een derde wordt geplaatst; `none`: hij werkt bij de werkgever zelf. -/
  ter : Option Terbeschikkingstelling := none
  herbezetting : Option Herbezetting := none
  /-- Het contract en de dag waartegen is opgezegd, voor art. 7:677 lid 4. De dag van opzegging, de dringende reden en de proeftijd komen uit `opzegging`. -/
  voortijdig : Option Staandevoetzaak := none
  deriving Repr

/-- Is het "een werkgever als bedoeld in artikel 690"? -/
@[artikel "7:681" 1, artikel "7:690"]
def Vernietigingsgeval.uitzend (v : Vernietigingsgeval) : Bool := v.ter.any (art7_690_uitzendovereenkomst v.contract)

/-- De dag van de opzegging. -/
@[artikel "7:681" 1]
def Vernietigingsgeval.op (v : Vernietigingsgeval) : Dag := v.opzegging.geval.op

/-- Art. 7:681 lid 1 onder a tot en met e: doet dit onderdeel zich voor? -/
@[artikel "7:681" 1, artikel "7:670" 1, artikel "7:671" 1]
def Vernietigingsgeval.valtOnder (v : Vernietigingsgeval) : Vernietigingsonderdeel → Bool
  | .a => v.opzegging.stand v.feiten == .nietRechtsgeldig
  | .b => !(v.opzegging.verboden v.feiten).isEmpty
  | .c => v.onderscheid.any (·.verboden v.contract v.ter)
  | .d => !v.uitzend && v.herbezetting.any (·.gepasseerd false (v.opzegging.geval.grond.map (·.grond)) v.op)
  | .e => v.uitzend && v.herbezetting.any (·.gepasseerd true (v.opzegging.geval.grond.map (·.grond)) v.op)

/-- Art. 7:681 lid 1: de onderdelen waarop de werknemer een verzoek kan steunen. Is de opzegging er volgens art. 7:671 lid 4 nooit geweest, dan zijn er geen. -/
@[artikel "7:681" 1, artikel "7:671" 4]
def Vernietigingsgeval.onderdelen (v : Vernietigingsgeval) : List Vernietigingsonderdeel :=
  if v.opzegging.stand v.feiten == .geachtNietGedaan then [] else [Vernietigingsonderdeel.a, .b, .c, .d, .e].filter v.valtOnder

/-- Art. 7:681 lid 1 onder b met `Eldersverbod.eigenGevolg`: maakt een andere wet de opzegging zelf al nietig? Dan is geen verzoek nodig. -/
@[artikel "7:681" 1]
def Vernietigingsgeval.nietigDoorAndereWet (v : Vernietigingsgeval) : Bool := (v.opzegging.verboden v.feiten).any fun
  | .elders e => e.eigenGevolg == some .nietig
  | .lid _ => false

/-- Wat de rechter na een ontslag voor de werknemer kan doen. -/
@[artikel "7:681" 1, artikel "7:682" 1, artikel "7:683" 3]
inductive Ontslaggevolg where
  /-- "de opzegging … vernietigen": de overeenkomst is nooit geëindigd. -/
  | vernietiging
  /-- "de werkgever veroordelen de arbeidsovereenkomst te herstellen". -/
  | herstel
  /-- "een billijke vergoeding". De wet noemt geen hoogste bedrag. -/
  | billijkeVergoeding
  deriving DecidableEq, Repr

/-- Art. 7:681 lid 1: wat de kantonrechter kan doen. -/
@[artikel "7:681" 1]
def Vernietigingsgeval.gevolgen (v : Vernietigingsgeval) : List Ontslaggevolg := if v.onderdelen.isEmpty then [] else [.vernietiging, .billijkeVergoeding]

/-- Een verzoek aan de rechter na een ontslag: wie het doet en wat hij vraagt. -/
@[artikel "7:681" 1, artikel "7:682" 1, artikel "7:682" 7]
structure Ontslagverzoek where
  door : Arbeidspartij := .werknemer
  vraagt : List Ontslaggevolg
  /-- Hij vraagt ook de vergoeding van art. 7:682 lid 7. -/
  vraagtLid7 : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:681 lid 1 en 7:682 lid 1 tot en met 5: kan de rechter dit gevolg uitspreken? Alleen "op verzoek van de werknemer", alleen wat hij vraagt, en alleen wat de wet in dit geval kent (`mogelijk`). -/
@[artikel "7:681" 1, artikel "7:682" 1, artikel "7:682" 2, artikel "7:682" 3, artikel "7:682" 4, artikel "7:682" 5]
def Ontslagverzoek.toewijsbaar (r : Ontslagverzoek) (mogelijk : List Ontslaggevolg) (g : Ontslaggevolg) : Bool := r.door == .werknemer && r.vraagt.contains g && mogelijk.contains g

/-- Art. 7:681 lid 1 en 7:682 lid 1 tot en met 5, "of": kan de rechter dit alles samen toewijzen? Hoogstens één gevolg. Een leeg lijstje: hij wijst alles af. -/
@[artikel "7:681" 1, artikel "7:682" 1, artikel "7:682" 2, artikel "7:682" 3, artikel "7:682" 4, artikel "7:682" 5]
def Ontslagverzoek.uitspraakMogelijk (r : Ontslagverzoek) (mogelijk toegewezen : List Ontslaggevolg) : Bool := decide (toegewezen.length ≤ 1) && toegewezen.all (r.toewijsbaar mogelijk)

/-- **De werknemer krijgt zijn baan terug of geld, niet allebei**, ook als hij beide vraagt en beide kunnen. De rechter kan ook alles afwijzen. -/
theorem Ontslagverzoek.hoogstensEen (r : Ontslagverzoek) (mogelijk : List Ontslaggevolg) (a b : Ontslaggevolg) (l : List Ontslaggevolg) : r.uitspraakMogelijk mogelijk (a :: b :: l) = false ∧ r.uitspraakMogelijk mogelijk [a] = r.toewijsbaar mogelijk a ∧ r.uitspraakMogelijk mogelijk [] = true := by
  simp [Ontslagverzoek.uitspraakMogelijk]

/-- Een opzegging op 1 september 2026 zonder toestemming of instemming. -/
def voorbeeldVernietiging : Vernietigingsgeval := { opzegging := { geval := { op := Datum.nr ⟨2026, 9, 1⟩ } } }

/-- Een opzegging op 1 september 2026 met toestemming, om deze omstandigheden. -/
def voorbeeldOpgezegdMetToestemming (o : Ontslagomstandigheden) : Werkgeversopzegging := { geval := { op := Datum.nr ⟨2026, 9, 1⟩, grond := some o }, toestemming671a := true }

/-- **Wie zonder toestemming, instemming of andere goede weg wordt ontslagen, kan zijn baan of geld vragen.** Dat geldt ook bij een ontslag op staande voet zonder dringende reden. Met toestemming, in de proeftijd of na een geldige instemming kan het niet. -/
theorem art7_681_lid1_a : let v := voorbeeldVernietiging; let met (w : Werkgeversopzegging) := ({ v with opzegging := w } : Vernietigingsgeval).onderdelen; let w := v.opzegging; let voet (reden : Bool) := { w with geval := { w.geval with staandeVoet := some ⟨reden, true, true⟩ } }
    v.onderdelen = [.a] ∧ v.gevolgen = [.vernietiging, .billijkeVergoeding] ∧ met (voet false) = [.a] ∧ met (voet true) = [] ∧ met { w with toestemming671a := true } = [] ∧ met { w with geval := { w.geval with proeftijdTot := some w.geval.op } } = [] ∧
    met { w with instemming := some { dagtekening := w.geval.op } } = [] ∧ ({ v with opzegging := { w with toestemming671a := true } } : Vernietigingsgeval).gevolgen = [] := by decide +kernel

/-- **Ook met toestemming van het UWV mag een zieke of een vakbondslid om zijn lidmaatschap niet worden ontslagen.** Een verbod uit een andere wet telt even zwaar. Stemt de zieke schriftelijk in, dan valt het verbod weg. -/
theorem art7_681_lid1_b : let v (f : Opzegfeiten) : Vernietigingsgeval := { opzegging := voorbeeldOpgezegdMetToestemming (.vervallen (.maatregelen true true true 26)), feiten := f }; let ziek : Opzegfeiten := { ziekte := voorbeeldZiek ⟨2026, 8, 1⟩ }
    (v ziek).onderdelen = [.b] ∧ (v { redenen := [.vakbond true .lidmaatschap] }).onderdelen = [.b] ∧ (v { elders := [.wms3lid12 true] }).onderdelen = [.b] ∧ (v { elders := [.wms3lid12 false] }).onderdelen = [] ∧ (v {}).onderdelen = [] ∧
    { v ziek with opzegging := { (v ziek).opzegging with instemming := some { dagtekening := Datum.nr ⟨2026, 9, 1⟩ } } }.onderdelen = [] := by decide +kernel

/-- **Een leraar die om zijn werk voor de medezeggenschapsraad wordt ontslagen, hoeft de rechter niet om vernietiging te vragen**: de Wet medezeggenschap op scholen maakt zo'n ontslag zelf nietig. Bij een opzegverbod uit het Burgerlijk Wetboek moet hij wel naar de rechter. -/
theorem art7_681_lid1_b_nietig : let v (f : Opzegfeiten) : Vernietigingsgeval := { voorbeeldVernietiging with feiten := f }
    (v { elders := [.wms3lid13 true] }).nietigDoorAndereWet = true ∧ (v { elders := [.wms3lid13 true] }).gevolgen = [.vernietiging, .billijkeVergoeding] ∧ (v { elders := [.wms3lid12 true] }).nietigDoorAndereWet = false ∧
    (v { ziekte := voorbeeldZiek ⟨2026, 8, 1⟩ }).nietigDoorAndereWet = false ∧ (v { ziekte := voorbeeldZiek ⟨2026, 8, 1⟩, elders := [.wms3lid13 true] }).nietigDoorAndereWet = true ∧ (v {}).nietigDoorAndereWet = false := by decide +kernel

/-- **Ontslag om geslacht, zwangerschap of arbeidsduur is verboden, ook in de proeftijd en met toestemming.** Treft een neutrale maatstaf vooral vrouwen, dan kan een goede reden de werkgever redden; bij openlijk onderscheid niet. Ontslag omdat iemand intimidatie afwees, is ook verboden. -/
theorem art7_681_lid1_c : let w := voorbeeldVernietiging.opzegging; let proef := { w with geval := { w.geval with proeftijdTot := some w.geval.op } }
    let o (w : Werkgeversopzegging) (x : Onderscheidsopzegging) := ({ opzegging := w, onderscheid := [x] } : Vernietigingsgeval).onderdelen; let handtastelijk : Onderscheidsgedraging := .seksueleIntimidatie true { gevolg := true }
    o proef (.geslacht voorbeeldOnderscheid none) = [.c] ∧ o { w with toestemming671a := true } (.geslacht (.behandeling .zwangerschap true false) none) = [.c] ∧ o w (.geslacht voorbeeldOnderscheid none) = [.a, .c] ∧ o proef (.geslacht voorbeeldOnderscheid (some {})) = [.c] ∧
    o proef (.geslacht (.neutraleMaatstaf true) none) = [.c] ∧ o proef (.geslacht (.neutraleMaatstaf true) (some {})) = [] ∧ o proef (.geslacht (.neutraleMaatstaf false) none) = [] ∧ o proef (.intimidatie handtastelijk .afgewezen) = [.c] ∧ o proef (.intimidatie handtastelijk .anders) = [] ∧
    o proef (.arbeidsduur false) = [.c] ∧ o proef (.arbeidsduur true) = [] ∧ o proef (.ander true) = [.c] ∧ o proef (.ander false) = [] := by decide +kernel

/-- **Opzeggen omdat iemand tijdelijk werkt, mag alleen met een goede reden.** Een uitzendkracht kan zich niet op art. 7:649 beroepen, wel op art. 7:648. Voor het loon van een tijdelijke werknemer geldt dezelfde maatstaf; een tijdelijk contract niet voortzetten is geen opzegging en valt er niet onder (lezing 11). -/
theorem art7_681_lid1_c_tijdelijk (goed : Bool) : let o (ter : Option Terbeschikkingstelling) (x : Onderscheidsopzegging) := x.verboden voorbeeldTijdelijk ter; let bureau : Option Terbeschikkingstelling := some ⟨true, true, true⟩
    o none (.tijdelijk goed) = !goed ∧ o bureau (.tijdelijk goed) = false ∧ o bureau (.arbeidsduur false) = true ∧
    o none (.tijdelijk goed) = art7_649_lid1_verboden { verschil := .tijdelijkKarakter, objectiefGerechtvaardigd := goed } voorbeeldTijdelijk none ∧
    art7_649_lid1_verboden { verschil := .tijdelijkKarakter, punt := .bijVoortzetten, objectiefGerechtvaardigd := goed } voorbeeldTijdelijk none = false := by cases goed <;> decide

/-- **Een verbod op onderscheid helpt alleen als de opzegging zelf dat onderscheid is.** Kreeg een vrouw, een deeltijder of een tijdelijke werknemer een bonus niet, dan is dat verboden, maar een ontslag met toestemming wordt daardoor niet vernietigbaar. Dat is zo als de opzegging geen onderscheid maakt, en bij een deeltijder of een tijdelijke werknemer ook als zij dat wel doet maar daar een goede reden voor is. -/
theorem art7_681_lid1_c_bonus : let w := voorbeeldVernietiging.opzegging; let goed := { w with toestemming671a := true }
    Onderscheidsgeval.verboden { gedraging := voorbeeldOnderscheid, moment := .arbeidsvoorwaarden } = true ∧ art7_648_lid1_verboden { verschil := .arbeidsduur } = true ∧ art7_649_lid1_verboden { verschil := .tijdelijkKarakter } voorbeeldTijdelijk none = true ∧
    ({ opzegging := goed } : Vernietigingsgeval).onderdelen = [] ∧ [Onderscheidsopzegging.geslacht (.behandeling .geslacht false true) none, .arbeidsduur true, .tijdelijk true].map (fun o => ({ opzegging := goed, onderscheid := [o] } : Vernietigingsgeval).onderdelen) = [[], [], []] ∧
    ({ opzegging := goed, onderscheid := [.arbeidsduur false] } : Vernietigingsgeval).onderdelen = [.c] ∧ ({ opzegging := goed, onderscheid := [.tijdelijk false] } : Vernietigingsgeval).onderdelen = [.c] := by decide +kernel

/-- **Wie zich op een verbod op onderscheid beroept of een collega daarbij helpt, mag daarom niet worden ontslagen.** Alles wat art. 7:646 lid 14, 7:648 lid 4 en 7:649 lid 4 beschermen, telt ook hier. Art. 7:681 gaat verder: ook een beroep op een ander lid telt, zoals op het vermoeden van art. 7:646 lid 12. Alleen klagen zonder beroep op het verbod telt niet. -/
theorem art7_681_lid1_c_opkomen (o : Opkomen) (c : Contract) (ter : Option Terbeschikkingstelling) : let x (v : Onderscheidsverbod) := (Onderscheidsopzegging.opgekomen v o).verboden c ter
    (art7_646_lid14.beschermt o = true → x .bw646 = true) ∧ (art7_648_lid4.beschermt o = true → x .bw648 = true) ∧ ((art7_649_lid4 c ter).beschermt o = true → x .bw649 = true) ∧ (o.wijze = .klacht → x .bw646 = false ∧ x .bw648 = false ∧ x .bw649 = false ∧ x .ander = false) ∧
    (art7_649_lid5_geldt c ter = false → x .bw649 = false) ∧ art7_646_lid14.beschermt ⟨.beroep, 12, false⟩ = false ∧ (Onderscheidsopzegging.opgekomen .bw646 ⟨.beroep, 12, false⟩).verboden c ter = true ∧ (Onderscheidsopzegging.opgekomen .ander ⟨.bijstand, 1, true⟩).verboden c ter = true := by
  obtain ⟨w, l, i⟩ := o
  cases w <;> cases h : art7_649_lid5_geldt c ter <;> simp [Onderscheidsopzegging.verboden, Benadelingsverbod.beschermt, art7_646_lid14, art7_648_lid4, art7_649_lid4, h]

/-- **Neemt de werkgever binnen 26 weken een ander aan, dan kan de ontslagen werknemer alsnog vernietiging vragen**, ook al was het ontslag zelf in orde. Voor een uitzendwerkgever geldt onderdeel e, voor een ander onderdeel d; nooit allebei. -/
theorem art7_681_lid1_d_e : let op := Datum.nr ⟨2026, 9, 1⟩; let v (u : Bool) (d : Dag) (w : Werkgelijkheid) (o : Ontslagomstandigheden) : List Vernietigingsonderdeel := ({ opzegging := voorbeeldOpgezegdMetToestemming o, ter := if u then some ⟨true, true, true⟩ else none, herbezetting := some { op := d, werk := w } } : Vernietigingsgeval).onderdelen
    let sluiting : Ontslagomstandigheden := .vervallen .eindeOnderneming
    v false (op + 182) .dezelfde sluiting = [.d] ∧ v true (op + 182) .dezelfde sluiting = [.e] ∧ v false (op + 183) .dezelfde sluiting = [] ∧ v true (op + 183) .dezelfde sluiting = [] ∧ v false op .vergelijkbaar sluiting = [] ∧ v true op .vergelijkbaar sluiting = [.e] ∧
    v false op .dezelfde (.langdurigZiek true ⟨26, 26⟩) = [] ∧ [none, some ⟨true, true, true⟩].map (fun ter => ({ opzegging := voorbeeldOpgezegdMetToestemming sluiting, ter := ter } : Vernietigingsgeval).onderdelen) = [[], []] := by decide +kernel

/-- **Trekt de werknemer zijn instemming op tijd in, dan heeft hij art. 7:681 niet nodig**: er is dan geen opzegging meer om te vernietigen. -/
theorem art7_681_en_7_671_lid4 (v : Vernietigingsgeval) (h : v.opzegging.stand v.feiten = .geachtNietGedaan) : v.onderdelen = [] ∧ v.gevolgen = [] := by
  simp [Vernietigingsgeval.gevolgen, Vernietigingsgeval.onderdelen, h]

/-- **De rechter doet alleen wat de werknemer vraagt, en de werkgever kan zijn eigen opzegging niet laten vernietigen.** Herstel kent art. 7:681 niet: vernietigen maakt dat overbodig. -/
theorem art7_681_lid1_verzoek (v : Vernietigingsgeval) (h : v.onderdelen ≠ []) (vraagt : List Ontslaggevolg) (g : Ontslaggevolg) : let t (r : Ontslagverzoek) := r.toewijsbaar v.gevolgen
    t { vraagt := [.vernietiging] } .vernietiging = true ∧ t { vraagt := [.vernietiging] } .billijkeVergoeding = false ∧ t { vraagt := [.billijkeVergoeding] } .vernietiging = false ∧ t { vraagt := [.billijkeVergoeding] } .billijkeVergoeding = true ∧
    t { vraagt := vraagt } .herstel = false ∧ t { door := .werkgever, vraagt := vraagt } g = false := by
  have e : v.gevolgen = [.vernietiging, .billijkeVergoeding] := by simp [Vernietigingsgeval.gevolgen, h]
  have k : (Arbeidspartij.werkgever == .werknemer) = false := rfl
  simp only [Ontslagverzoek.toewijsbaar, e, k, Bool.false_and]
  refine ⟨by decide, by decide, by decide, by decide, ?_, trivial⟩
  have n : [Ontslaggevolg.vernietiging, .billijkeVergoeding].contains .herstel = false := by decide
  simp only [n, Bool.and_false]

/-- Art. 7:681 lid 2: hoe dwingend lid 1 is. Ten nadele is hier: het beding sluit de bevoegdheid uit of beperkt haar. -/
@[artikel "7:681" 2]
def art7_681_lid2_dwang : Arbeidsdwang := .tenNadeleAlleen [] (some .nietig)

/-- Art. 7:677 lid 4, laatste zin: kan de werknemer deze opzegging ook laten vernietigen omdat een contract dat niet tussentijds kan worden opgezegd, te vroeg is beëindigd? -/
@[artikel "7:677" 4]
def Vernietigingsgeval.vernietigbaarLid4 (v : Vernietigingsgeval) : Bool := v.opzegging.stand v.feiten != .geachtNietGedaan && v.voortijdig.any fun z =>
  Staandevoetzaak.vernietigbaar { z with handeling := { z.handeling with geval := { z.handeling.geval with op := v.op, door := .werkgever }, staandeVoet := v.opzegging.geval.staandeVoet, proeftijdTot := v.opzegging.geval.proeftijdTot } }

/-- Is de opzegging vernietigbaar: geldt zij, tot de rechter haar op verzoek van de werknemer vernietigt? -/
@[artikel "7:680a", artikel "7:681" 1, artikel "7:677" 4]
def Vernietigingsgeval.vernietigbaar (v : Vernietigingsgeval) : Bool := !v.nietigDoorAndereWet && (!v.onderdelen.isEmpty || v.vernietigbaarLid4)

/-- Art. 7:680a met 7:681 en 7:677 lid 4: een looneis van de werknemer na deze opzegging. De rechter kan haar alleen op grond van art. 7:680a matigen als de werknemer haar op de vernietigbaarheid grondt (`e.opVernietigbaarheid`) en de opzegging dat ook is. Loon van voor het ontslag valt er dus buiten. -/
@[artikel "7:680a", artikel "7:681" 1, artikel "7:677" 4]
def Vernietigingsgeval.looneis (v : Vernietigingsgeval) (e : Loondoorbetalingseis) : Loondoorbetalingseis := { e with opVernietigbaarheid := e.opVernietigbaarheid && v.vernietigbaar }

/-- Een contract voor twee jaar dat niet tussentijds kan worden opgezegd, met toestemming opgezegd tegen 31 oktober 2026. -/
def voorbeeldVoortijdig : Vernietigingsgeval := { opzegging := voorbeeldOpgezegdMetToestemming (.vervallen .eindeOnderneming), voortijdig := some { voorbeeldStaandeVoet .werkgever (voorbeeldTijdelijkContract []) false with handeling := { (voorbeeldStaandeVoet .werkgever (voorbeeldTijdelijkContract []) false).handeling with tegen := Datum.nr ⟨2026, 10, 31⟩ } } }

/-- **Een tijdelijk contract dat te vroeg wordt opgezegd, kan de werknemer ook laten vernietigen als de werkgever toestemming had.** Dan helpt art. 7:681 niet, maar art. 7:677 lid 4 wel. Eindigt het contract nog in de proeftijd, is er een terecht ontslag op staande voet of kan het contract tussentijds worden opgezegd, dan kan het niet. -/
theorem art7_677_lid4_naast_7_681 : let v := voorbeeldVoortijdig; let met (f : Opzeggeval → Opzeggeval) : Vernietigingsgeval := { v with opzegging := { v.opzegging with geval := f v.opzegging.geval } }
    v.onderdelen = [] ∧ v.vernietigbaarLid4 = true ∧ v.vernietigbaar = true ∧ { v with voortijdig := none }.vernietigbaar = false ∧ (met fun g => { g with proeftijdTot := some (Datum.nr ⟨2026, 10, 31⟩) }).vernietigbaarLid4 = false ∧ (met fun g => { g with proeftijdTot := some g.op }).vernietigbaarLid4 = true ∧ (met fun g => { g with staandeVoet := some ⟨true, true, true⟩ }).vernietigbaarLid4 = false ∧
    { v with voortijdig := some (voorbeeldStaandeVoet .werkgever (voorbeeldTijdelijkContract [.werkgever, .werknemer]) false) }.vernietigbaarLid4 = false ∧
    { v with opzegging := { v.opzegging with toestemming671a := false, instemming := some { dagtekening := Datum.nr ⟨2026, 9, 1⟩, herroeping := voorbeeldBedenkbrief ⟨2026, 9, 10⟩ } } }.vernietigbaarLid4 = false := by decide +kernel

/-- **Alleen de looneis na een vernietigbaar ontslag kan de rechter matigen**, of zij nu op art. 7:681 of op art. 7:677 lid 4 steunt. Is de opzegging niet te vernietigen, of maakt een andere wet haar al nietig, dan houdt de werknemer recht op alles wat hem toekomt. Ook achterstallig loon van voor het ontslag kan de rechter zo niet matigen. -/
theorem art7_680a_en_7_681 (v : Vernietigingsgeval) (e : Loondoorbetalingseis) (b : Option Nat) : (v.vernietigbaar = false → (v.looneis e).teBetalen b = e.toewijsbaar) ∧ (v.nietigDoorAndereWet = true → (v.looneis e).teBetalen b = e.toewijsbaar) ∧
    (e.opVernietigbaarheid = false → (v.looneis e).teBetalen b = e.toewijsbaar) ∧ (v.vernietigbaar = true → v.looneis e = e) ∧ voorbeeldVernietiging.vernietigbaar = true ∧ voorbeeldVoortijdig.vernietigbaar = true ∧
    { voorbeeldVernietiging with feiten := { elders := [.wms3lid13 true] } }.vernietigbaar = false ∧ { voorbeeldVernietiging with opzegging := { voorbeeldVernietiging.opzegging with instemming := some voorbeeldHerroepen } }.vernietigbaar = false := by
  have n (h : v.vernietigbaar = false) : (v.looneis e).teBetalen b = e.toewijsbaar := by cases b <;> simp [Vernietigingsgeval.looneis, Loondoorbetalingseis.teBetalen, h]
  exact ⟨n, fun h => n (by simp [Vernietigingsgeval.vernietigbaar, h]), fun h => by cases b <;> simp [Vernietigingsgeval.looneis, Loondoorbetalingseis.teBetalen, h], fun h => by simp [Vernietigingsgeval.looneis, h], by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## Herstel of een vergoeding na opzegging (art. 7:682 lid 1, 2, 3 en 7) -/

/-- Een opzegging door de werkgever, met alles wat art. 7:682 wil weten. -/
@[artikel "7:682" 1, artikel "7:682" 2, artikel "7:682" 3]
structure Herstelgeval where
  opzegging : Werkgeversopzegging
  feiten : Opzegfeiten := {}
  /-- Of de werknemer kon worden herplaatst (art. 7:669 lid 1). -/
  herplaatsing : Herplaatsing := { redelijkeTermijn := 0 }
  /-- De opzegging is "het gevolg van ernstig verwijtbaar handelen of nalaten van de werkgever" (oordeel). -/
  verwijtWerkgever : Bool := false
  /-- Lid 1 onder b: "herstel in redelijkheid niet mogelijk is" (oordeel). -/
  herstelOnmogelijk : Bool := false
  /-- Lid 1 onder b: dat komt door "een omstandigheid waarbij sprake is van ernstig verwijtbaar handelen of nalaten van de werkgever" (oordeel). -/
  onmogelijkDoorWerkgever : Bool := false
  deriving DecidableEq, Repr

/-- De redelijke grond waarop is opgezegd, met de mogelijkheid van herplaatsing. -/
@[artikel "7:682" 1, artikel "7:669" 1]
def Herstelgeval.grondgeval (h : Herstelgeval) : Option Grondgeval :=
  h.opzegging.geval.grond.map fun o => { omstandigheden := o, ziekte := h.feiten.ziekte, herplaatsing := h.herplaatsing, geestelijkAmbt := h.opzegging.geestelijkAmbt }

/-- Is "de opzegging in strijd … met artikel 669"? Een terechte opzegging om een dringende reden is dat niet (lezing 9). -/
@[artikel "7:682" 2, artikel "7:682" 3, artikel "7:669" 1]
def Herstelgeval.strijdMet669 (h : Herstelgeval) : Bool := !h.opzegging.geval.staandeVoet.any (·.terecht) && !art7_669_toegestaan h.grondgeval h.opzegging.geval.leeftijd h.opzegging.geval.proeftijdTot h.opzegging.geval.op

/-- Is zij in strijd met art. 7:669 lid 1 (lezing 5): kon de werknemer worden herplaatst, of is er helemaal geen grond genoemd? -/
@[artikel "7:682" 1, artikel "7:669" 1]
def Herstelgeval.strijdMetLid1 (h : Herstelgeval) : Bool := h.strijdMet669 && h.grondgeval.all (!·.herplaatsingGeenBeletsel h.opzegging.geval.op)

/-- Is zij in strijd met een van deze onderdelen van art. 7:669 lid 3: is op die grond opgezegd zonder dat eraan is voldaan? -/
@[artikel "7:682" 1, artikel "7:669" 3]
def Herstelgeval.strijdMetLid3 (h : Herstelgeval) (onderdelen : List RedelijkeOntslaggrond) : Bool :=
  h.strijdMet669 && h.grondgeval.any fun g => onderdelen.contains g.omstandigheden.grond && !g.omstandigheden.redelijk g.ziekte h.opzegging.geval.op

/-- Is op deze grond opgezegd? -/
@[artikel "7:682" 1, artikel "7:682" 7]
def Herstelgeval.opGrond (h : Herstelgeval) (grond : RedelijkeOntslaggrond) : Bool := h.opzegging.geval.grond.any (·.grond == grond)

/-- Art. 7:682 lid 1, 2, 3 en 7, aanhef: gaat dit lid over deze werknemer? Lid 1: opgezegd met toestemming. Lid 2: art. 7:671 lid 1 onder d of h. Lid 3: onder e of f. Lid 7: onder d, e, f of h. Een opzegging die er nooit is geweest, telt niet. -/
@[artikel "7:682" 1, artikel "7:682" 2, artikel "7:682" 3, artikel "7:682" 7]
def Herstelgeval.gaatOverHem (h : Herstelgeval) (lid : Nat) : Bool := h.opzegging.stand h.feiten != .geachtNietGedaan && match lid with
  | 1 => h.opzegging.viaWeg .toestemming
  | 2 => h.opzegging.viaWeg .huishouden || h.opzegging.viaWeg .grondslag
  | 3 => h.opzegging.viaWeg .bestuurder || h.opzegging.viaWeg .geestelijkAmbt
  | 7 => [OpzegrouteZonderInstemming.huishouden, .bestuurder, .geestelijkAmbt, .grondslag].any h.opzegging.viaWeg
  | _ => false

/-- Art. 2:37 lid 6, 2:53a lid 1, 2:134 lid 3, 2:244 lid 3 en 2:298a lid 1: verbiedt Boek 2 de rechter om herstel uit te spreken voor deze bestuurder? Niet bij een buitenlandse rechtspersoon (lezing 10). -/
@[artikel "7:682" 1, artikel "7:682" 2, artikel "7:682" 4, artikel "7:682" 5, artikel "7:683" 3, artikel "2:134" 3, artikel "2:244" 3, artikel "2:37" 6, artikel "2:298a" 1]
def Bestuurdersfunctie.herstelVerboden (b : Bestuurdersfunctie) : Bool := b != .vergelijkbaarBuitenlands && b.herstelUitgesloten

/-- Is herstel mogelijk? Nooit als Boek 2 het verbiedt. Lid 1 onder a: bij strijd met art. 7:669 lid 1 of lid 3 onder a of b. Lid 2 onder a: bij elke strijd met art. 7:669. Lid 3 kent geen herstel. -/
@[artikel "7:682" 1, artikel "7:682" 2, artikel "7:682" 3]
def Herstelgeval.herstelMogelijk (h : Herstelgeval) (lid : Nat) : Bool := h.gaatOverHem lid && !h.opzegging.bestuurder.herstelVerboden && match lid with
  | 1 => h.strijdMetLid1 || h.strijdMetLid3 [.a, .b]
  | 2 => h.strijdMet669
  | _ => false

/-- Is een billijke vergoeding mogelijk? Lid 1 onder b: bij strijd met lid 1 of lid 3 onder a, als herstel door de werkgever onmogelijk is. Lid 1 onder c: bij langdurige ziekte door ernstig verwijtbaar handelen. Lid 2 onder b: bij ernstig verwijtbaar handelen. Lid 3: daarbij, of bij strijd met art. 7:669. -/
@[artikel "7:682" 1, artikel "7:682" 2, artikel "7:682" 3]
def Herstelgeval.vergoedingMogelijk (h : Herstelgeval) (lid : Nat) : Bool := h.gaatOverHem lid && match lid with
  | 1 => ((h.strijdMetLid1 || h.strijdMetLid3 [.a]) && h.herstelOnmogelijk && h.onmogelijkDoorWerkgever) || (h.opGrond .b && h.verwijtWerkgever)
  | 2 => h.verwijtWerkgever
  | 3 => h.strijdMet669 || h.verwijtWerkgever
  | _ => false

/-- Art. 7:682 lid 1, 2 en 3: wat de rechter op grond van dit lid kan doen. -/
@[artikel "7:682" 1, artikel "7:682" 2, artikel "7:682" 3]
def Herstelgeval.gevolgen (h : Herstelgeval) (lid : Nat) : List Ontslaggevolg := (if h.herstelMogelijk lid then [.herstel] else []) ++ if h.vergoedingMogelijk lid then [.billijkeVergoeding] else []

/-- Een opzegging met toestemming op 1 september 2026 om deze omstandigheden. -/
def voorbeeldHerstel (o : Ontslagomstandigheden) : Herstelgeval := { opzegging := voorbeeldOpgezegdMetToestemming o }

/-- **Gaf het UWV ten onrechte toestemming, dan kan de rechter de werkgever tot herstel veroordelen.** Dat is zo als er geen noodzaak was, als de werknemer kon worden herplaatst, en als hij niet lang genoeg ziek was. Was het ontslag terecht, dan kan het niet. -/
theorem art7_682_lid1_a : let r (weken : Nat) : Ontslagomstandigheden := .vervallen (.maatregelen true true true weken); let g (h : Herstelgeval) := h.gevolgen 1; let plek : Herplaatsing := { redelijkeTermijn := 30, zonderScholing := some 1 }
    let ziek (van : Datum) : Herstelgeval := { voorbeeldHerstel (.langdurigZiek true ⟨26, 26⟩) with feiten := { ziekte := voorbeeldZiek van } }
    g (voorbeeldHerstel (r 25)) = [.herstel] ∧ g (voorbeeldHerstel (r 26)) = [] ∧ g { voorbeeldHerstel (r 26) with herplaatsing := plek } = [.herstel] ∧ g (ziek ⟨2024, 9, 1⟩) = [] ∧ g (ziek ⟨2024, 9, 2⟩) = [.herstel] ∧ g { ziek ⟨2024, 9, 1⟩ with herplaatsing := plek } = [.herstel] ∧
    g { voorbeeldHerstel (r 25) with opzegging := { (voorbeeldHerstel (r 25)).opzegging with toestemming671a := false } } = [] := by decide +kernel

/-- **Kan de werknemer door toedoen van de werkgever niet terug, dan komt er geld voor in de plaats.** Dat geldt bij een onterechte reorganisatie en als hij kon worden herplaatst. Was hij alleen niet lang genoeg ziek, dan geeft onderdeel b geen vergoeding. -/
theorem art7_682_lid1_b : let r (weken : Nat) : Ontslagomstandigheden := .vervallen (.maatregelen true true true weken); let plek : Herplaatsing := { redelijkeTermijn := 30, zonderScholing := some 1 }
    let g (onmogelijk doorWerkgever : Bool) (h : Herstelgeval) := { h with herstelOnmogelijk := onmogelijk, onmogelijkDoorWerkgever := doorWerkgever }.gevolgen 1; let ziek : Herstelgeval := { voorbeeldHerstel (.langdurigZiek true ⟨26, 26⟩) with feiten := { ziekte := voorbeeldZiek ⟨2024, 9, 2⟩ } }
    g true true (voorbeeldHerstel (r 25)) = [.herstel, .billijkeVergoeding] ∧ g true false (voorbeeldHerstel (r 25)) = [.herstel] ∧ g false true (voorbeeldHerstel (r 25)) = [.herstel] ∧ g true true (voorbeeldHerstel (r 26)) = [] ∧
    g true true ziek = [.herstel] ∧ g true true { ziek with herplaatsing := plek } = [.herstel, .billijkeVergoeding] := by decide +kernel

/-- Een werknemer die zonder toestemming is ontslagen om deze omstandigheden: een hulp in de huishouding, een leraar, een bestuurder of een geestelijke. -/
def voorbeeldHerstelZonder (route : OpzegrouteZonderInstemming) (o : Ontslagomstandigheden) : Herstelgeval :=
  let w : Werkgeversopzegging := { geval := { op := Datum.nr ⟨2026, 9, 1⟩, grond := some o } }
  { opzegging := match route with
    | .huishouden => { w with huis := some { dagenPerWeek := 3, taken := [.huishouden] } }
    | .grondslag => { w with school := some { wet := some .primair } }
    | .bestuurder => { w with bestuurder := .vanRechtspersoon .beslotenVennootschap }
    | .geestelijkAmbt => { w with geestelijkAmbt := true }
    | _ => w }

/-- **De directeur van een bv, nv, stichting of vereniging krijgt zijn baan nooit terug, ook niet als het UWV ten onrechte toestemming gaf.** Geld kan hij wel krijgen. Voor de directeur van een buitenlands bedrijf en van een kerkgenootschap geldt dat verbod niet. -/
theorem art7_682_en_2_134 : let h (b : Bestuurdersfunctie) : Herstelgeval := { voorbeeldHerstel (.vervallen (.maatregelen true true true 25)) with opzegging := { voorbeeldOpgezegdMetToestemming (.vervallen (.maatregelen true true true 25)) with bestuurder := b }, herstelOnmogelijk := true, onmogelijkDoorWerkgever := true }
    ([Rechtsvorm.naamlozeVennootschap, .beslotenVennootschap, .stichting, .vereniging].map fun v => ((h (.vanRechtspersoon v)).gevolgen 1, (h (.vanRechtspersoon v)).gevolgen 3)) = List.replicate 4 ([.billijkeVergoeding], [.billijkeVergoeding]) ∧
    [Bestuurdersfunctie.geen, .vanAndereRechtspersoon, .vergelijkbaarBuitenlands].map (fun b => (h b).gevolgen 1) = List.replicate 3 [.herstel, .billijkeVergoeding] ∧
    (let leraar := voorbeeldHerstelZonder .grondslag (.verstoord true false); leraar.gevolgen 2 = [.herstel] ∧ { leraar with opzegging := { leraar.opzegging with bestuurder := .vanRechtspersoon .stichting } }.gevolgen 2 = []) := by decide +kernel

/-- **Is iemand ziek geworden door ernstig wangedrag van de werkgever, dan is er een billijke vergoeding, ook als het ontslag na twee jaar ziekte terecht is.** Bij een reorganisatie geeft onderdeel c die niet. -/
theorem art7_682_lid1_c : let ziek : Herstelgeval := { voorbeeldHerstel (.langdurigZiek true ⟨26, 26⟩) with feiten := { ziekte := voorbeeldZiek ⟨2024, 9, 1⟩ }, verwijtWerkgever := true }
    ziek.strijdMet669 = false ∧ ziek.gevolgen 1 = [.billijkeVergoeding] ∧ { ziek with verwijtWerkgever := false }.gevolgen 1 = [] ∧ { voorbeeldHerstel (.vervallen .eindeOnderneming) with verwijtWerkgever := true }.gevolgen 1 = [] := by decide +kernel

/-- **Noemt de werkgever geen enkele grond, dan is herstel mogelijk**: art. 7:669 lid 1 eist er een. Er is dan geen grond van lid 3 die niet klopt, en geen ontslag wegens langdurige ziekte of een combinatie. Lid 7 geeft alleen zijn eigen vergoeding, geen billijke vergoeding. -/
theorem art7_682_zonderGrond : let h : Herstelgeval := { opzegging := { voorbeeldVernietiging.opzegging with toestemming671a := true }, verwijtWerkgever := true }
    h.gevolgen 1 = [.herstel] ∧ h.strijdMetLid1 = true ∧ h.strijdMetLid3 [.a, .b] = false ∧ [RedelijkeOntslaggrond.a, .b, .i].map h.opGrond = [false, false, false] ∧
    (let b : Herstelgeval := { opzegging := { voorbeeldVernietiging.opzegging with geestelijkAmbt := true }, verwijtWerkgever := true }; b.gaatOverHem 7 = true ∧ b.gevolgen 7 = [] ∧ b.gevolgen 3 = [.billijkeVergoeding]) := by decide +kernel

/-- **Een huishoudelijke hulp en een leraar kunnen hun baan terugkrijgen, een bestuurder en een geestelijke niet: die krijgen geld.** Was het ontslag terecht maar schoot de werkgever ernstig tekort, dan krijgen zij alle vier een billijke vergoeding. Elk valt onder zijn eigen lid. -/
theorem art7_682_lid2_lid3 : let g (r : OpzegrouteZonderInstemming) (grond verwijt : Bool) := [1, 2, 3].map ({ voorbeeldHerstelZonder r (.verstoord true grond) with verwijtWerkgever := verwijt }.gevolgen ·); let alle := [OpzegrouteZonderInstemming.huishouden, .grondslag, .bestuurder, .geestelijkAmbt]
    alle.map (g · false false) = [[[], [.herstel], []], [[], [.herstel], []], [[], [], [.billijkeVergoeding]], [[], [], [.billijkeVergoeding]]] ∧ alle.map (g · true false) = List.replicate 4 [[], [], []] ∧
    alle.map (g · true true) = [[[], [.billijkeVergoeding], []], [[], [.billijkeVergoeding], []], [[], [], [.billijkeVergoeding]], [[], [], [.billijkeVergoeding]]] ∧ g .huishouden false true = [[], [.herstel, .billijkeVergoeding], []] ∧
    g .dringendeReden false true = [[], [], []] := by decide +kernel

/-- **Ook een huishoudelijke hulp kan op staande voet weg zonder dat zij haar baan terugkrijgt**, als er een dringende reden was. Was die er niet, dan is herstel mogelijk. -/
theorem art7_682_lid2_staandeVoet : let g (reden : Bool) := let h := voorbeeldHerstelZonder .huishouden (.verwijtbaar true false); { h with opzegging := { h.opzegging with geval := { h.opzegging.geval with staandeVoet := some ⟨reden, true, true⟩ } } }.gevolgen 2
    g true = [] ∧ g false = [.herstel] := by decide +kernel

/-- **Art. 7:682 lid 7**: kan de rechter deze extra vergoeding toekennen? Alleen "op verzoek van een werknemer" die haar vraagt, als is opgezegd om een combinatie van gronden, en "ten hoogste de helft van de transitievergoeding, bedoeld in artikel 673, lid 2" (`Transitiegeval.hoogstensHelftTransitie`). In centen. -/
@[artikel "7:682" 7]
def Herstelgeval.lid7Mogelijk (h : Herstelgeval) (r : Ontslagverzoek) (t : Transitiegeval) (bedrag : Nat) : Bool := bedrag == 0 || (r.door == .werknemer && r.vraagtLid7 && h.gaatOverHem 7 && h.opGrond .i && t.hoogstensHelftTransitie bedrag)

/-- **Een bestuurder die om een optelsom van gronden wordt ontslagen, kan de helft van de transitievergoeding extra krijgen.** Dat geldt ook voor de huishoudelijke hulp, de leraar en de geestelijke, maar niet voor wie met toestemming is ontslagen. Bij € 12.000 is het hoogstens € 6.000. Hij moet er wel om vragen; de werkgever kan dat niet doen. -/
theorem art7_682_lid7 : let t := voorbeeldTransitie voorbeeldTransitiedeel; let i : Ontslagomstandigheden := .combinatie [.d, .g] true; let m (h : Herstelgeval) := h.lid7Mogelijk { vraagt := [], vraagtLid7 := true } t; let b := voorbeeldHerstelZonder .bestuurder i
    [OpzegrouteZonderInstemming.huishouden, .bestuurder, .geestelijkAmbt, .grondslag, .dringendeReden].map (fun r => m (voorbeeldHerstelZonder r i) 600000) = [true, true, true, true, false] ∧ m (voorbeeldHerstelZonder .bestuurder i) 600001 = false ∧
    m (voorbeeldHerstelZonder .bestuurder (.verstoord true true)) 1 = false ∧ m (voorbeeldHerstel i) 1 = false ∧ m (voorbeeldHerstel i) 0 = true ∧
    b.lid7Mogelijk { vraagt := [.billijkeVergoeding] } t 1 = false ∧ b.lid7Mogelijk { door := .werkgever, vraagt := [], vraagtLid7 := true } t 1 = false := by decide +kernel

/-- **De rechter die ontbindt en de rechter die achteraf oordeelt, hebben bij een combinatie van gronden dezelfde bovengrens** (art. 7:671b lid 8 en 7:682 lid 7). -/
theorem art7_682_lid7_en_7_671b (h : Herstelgeval) (r : Ontslagverzoek) (t : Transitiegeval) (b : Nat) (x : Bedragbreuk) (hr : r.door = .werknemer) (hv : r.vraagtLid7 = true) (g : h.gaatOverHem 7 = true) (i : h.opGrond .i = true) (hx : t.lid2Bedrag = some x) (hn : 0 < x.2) : h.lid7Mogelijk r t b = art7_671b_lid8_mogelijk .i (x.1 / x.2) b := by
  rw [art7_671b_lid8_en_7_673 t b x hx hn]
  by_cases k : b = 0 <;> simp [Herstelgeval.lid7Mogelijk, Transitiegeval.hoogstensHelftTransitie, g, i, k, hx, hr, hv]

/-! ## Herstel na een ontbinding, en hoe wordt hersteld (art. 7:682 lid 4, 5, 6 en 8) -/

/-- Art. 7:682 lid 4 en 5: wat de kantonrechter kan doen als de overeenkomst is ontbonden op grond a en een ander binnen 26 weken na de datum van de beschikking het werk krijgt. Lid 4 geldt voor een gewone werkgever, lid 5 voor een uitzendwerkgever. Verbiedt Boek 2 herstel, dan blijft de vergoeding over. -/
@[artikel "7:682" 4, artikel "7:682" 5]
def Werkgeversontbinding.gevolgenNaHerbezetting (v : Werkgeversontbinding) (uitzend : Bool) (h : Herbezetting) (lid : Nat) (bestuurder : Bestuurdersfunctie := .geen) : List Ontslaggevolg :=
  if lid == (if uitzend then 5 else 4) && h.gepasseerd uitzend (some v.grond) v.zaak.dagtekening then (if bestuurder.herstelVerboden then [] else [.herstel]) ++ [.billijkeVergoeding] else []

/-- **Ook na een ontbinding wegens een reorganisatie heeft de werknemer 26 weken voorrang**, geteld vanaf de beschikking en niet vanaf het einde van de overeenkomst. Hier is niet vernietiging maar herstel mogelijk. Na een ontbinding om een conflict geldt dit niet. -/
theorem art7_682_lid4_lid5 : let d := Datum.nr ⟨2026, 9, 1⟩; let g (o : Ontslagomstandigheden) (u : Bool) (op : Dag) (w : Werkgelijkheid) := [1, 2, 3, 4, 5].map ((voorbeeldOntbinding o).gevolgenNaHerbezetting u { op := op, werk := w } ·); let a : Ontslagomstandigheden := .vervallen .eindeOnderneming
    g a false (d + 182) .dezelfde = [[], [], [], [.herstel, .billijkeVergoeding], []] ∧ g a true (d + 182) .vergelijkbaar = [[], [], [], [], [.herstel, .billijkeVergoeding]] ∧ g a false (d + 183) .dezelfde = List.replicate 5 [] ∧ g a true (d + 183) .dezelfde = List.replicate 5 [] ∧
    g a false d .vergelijkbaar = List.replicate 5 [] ∧ g (.verstoord true true) false d .dezelfde = List.replicate 5 [] ∧
    (voorbeeldOntbinding a).gevolgenNaHerbezetting false { op := d } 4 (.vanRechtspersoon .beslotenVennootschap) = [.billijkeVergoeding] ∧ (voorbeeldOntbinding a).gevolgenNaHerbezetting true { op := d } 5 (.vanRechtspersoon .naamlozeVennootschap) = [.billijkeVergoeding] := by decide +kernel

/-- Een veroordeling om de arbeidsovereenkomst te herstellen. -/
@[artikel "7:682" 4, artikel "7:682" 5, artikel "7:682" 6]
structure Herstelveroordeling where
  /-- De dag met ingang waarvan zij wordt hersteld. -/
  vanaf : Dag
  /-- De rechter treft "voorzieningen omtrent de rechtsgevolgen van de onderbreking". -/
  voorzieningen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:682 lid 4, 5 en 6: is dit de juiste inhoud van een veroordeling op grond van dit lid? Bij lid 1 en 2 kiest de rechter het tijdstip en regelt hij de onderbreking; bij lid 4 en 5 is het "de dag waarop deze is geëindigd". `geeindigd`: die dag. -/
@[artikel "7:682" 4, artikel "7:682" 5, artikel "7:682" 6, artikel "7:683" 4]
def Herstelveroordeling.voldoet (h : Herstelveroordeling) (lid : Nat) (geeindigd : Dag) : Bool := match lid with
  | 1 | 2 => decide (geeindigd ≤ h.vanaf) && (h.voorzieningen || decide (h.vanaf ≤ geeindigd + 1))
  | 4 | 5 => h.vanaf == geeindigd
  | _ => false

/-- **Nam de werkgever te vroeg een ander aan, dan gaat het herstel altijd terug tot de dag van het einde; anders kiest de rechter de dag.** Zit er dan tijd tussen, dan moet hij daar iets over regelen, bijvoorbeeld over het gemiste loon. -/
theorem art7_682_lid6 (e n : Dag) (b : Bool) (l : Nat) (hl : l = 1 ∨ l = 2) (k : Nat) (hk : k = 4 ∨ k = 5) : ({ vanaf := e, voorzieningen := b } : Herstelveroordeling).voldoet l e = true ∧ ({ vanaf := e + 1, voorzieningen := b } : Herstelveroordeling).voldoet l e = true ∧
    ({ vanaf := e + 2 + n, voorzieningen := b } : Herstelveroordeling).voldoet l e = b ∧ ({ vanaf := e, voorzieningen := b } : Herstelveroordeling).voldoet l (e + 1) = false ∧
    ({ vanaf := e, voorzieningen := b } : Herstelveroordeling).voldoet k e = true ∧ ({ vanaf := e + 1 + n, voorzieningen := b } : Herstelveroordeling).voldoet k e = false ∧ ({ vanaf := e, voorzieningen := true } : Herstelveroordeling).voldoet 3 e = false := by
  have q (x y : Nat) : ¬ x + 2 + y ≤ x + 1 ∧ x ≤ x + 2 + y ∧ ¬ x + 1 + y = x ∧ ¬ x + 1 ≤ x := by omega
  obtain ⟨a, c, f, k⟩ := q e n
  rcases hl with rfl | rfl <;> rcases hk with rfl | rfl <;> simp [Herstelveroordeling.voldoet, a, c, f, k]

/-- Art. 7:682 lid 8: hoe dwingend een lid is. Ten nadele is hier: het beding sluit de bevoegdheid uit of beperkt haar. `none`: lid 8 noemt het lid niet. Lid 6 is een opdracht aan de rechter. -/
@[artikel "7:682" 8]
def art7_682_lid8_dwang (lid : Nat) : Option Arbeidsdwang := if [1, 2, 3, 4, 5, 7].contains lid then some (.tenNadeleAlleen [] (some .nietig)) else none

/-- **Niemand kan vooraf afstand doen van zijn recht om een ontslag aan de rechter voor te leggen**, ook niet in een cao. Een beding dat de werknemer meer geeft, mag wel. Lid 8 noemt alleen lid 6 niet. -/
theorem art7_681_lid2_en_7_682_lid8 (b : Afspraakbron) : art7_681_lid2_dwang.beding b true = .nietig ∧ art7_681_lid2_dwang.beding b false = .geldig ∧
    [1, 2, 3, 4, 5, 6, 7].map (fun l => (art7_682_lid8_dwang l).map (·.beding b true)) = [some .nietig, some .nietig, some .nietig, some .nietig, some .nietig, none, some .nietig] := by cases b <;> decide

/-! ## De weg van art. 7:681 en die van art. 7:682 -/

/-- **Ontslag in strijd met art. 7:671 en ontslag zonder goede grond zijn twee verschillende wegen.** Gaat een van de leden 1, 2, 3 en 7 van art. 7:682 over de werknemer, dan had de werkgever een van de gevallen van art. 7:671 lid 1, en is art. 7:681 lid 1 onder a dicht. Andersom: kan de werknemer een beroep doen op onderdeel a, dan geeft geen van die leden hem iets. -/
theorem art7_681_onderA_en_7_682 (v : Vernietigingsgeval) (h : Herstelgeval) (ho : h.opzegging = v.opzegging) (lid : Nat) : (h.gaatOverHem lid = true → Vernietigingsonderdeel.a ∉ v.onderdelen) ∧ (Vernietigingsonderdeel.a ∈ v.onderdelen → h.gaatOverHem lid = false ∧ h.gevolgen lid = []) := by
  suffices s : h.gaatOverHem lid = true → Vernietigingsonderdeel.a ∉ v.onderdelen by
    refine ⟨s, fun m => ?_⟩
    have g : h.gaatOverHem lid = false := by
      cases e : h.gaatOverHem lid
      · rfl
      · exact absurd m (s e)
    exact ⟨g, by simp [Herstelgeval.gevolgen, Herstelgeval.herstelMogelijk, Herstelgeval.vergoedingMogelijk, g]⟩
  intro k
  have weg : ∃ r, v.opzegging.viaWeg r = true := by
    simp only [Herstelgeval.gaatOverHem, ho, Bool.and_eq_true] at k
    have k := k.2
    split at k
    · exact ⟨_, k⟩
    · rcases (Bool.or_eq_true _ _).mp k with k | k <;> exact ⟨_, k⟩
    · rcases (Bool.or_eq_true _ _).mp k with k | k <;> exact ⟨_, k⟩
    · obtain ⟨r, _, hr⟩ := List.any_eq_true.1 k; exact ⟨r, hr⟩
    · exact absurd k (by decide)
  obtain ⟨r, hr⟩ := weg
  have ne : v.opzegging.wegen.isEmpty = false := by
    have m : r ∈ v.opzegging.wegen := List.mem_filter.2 ⟨by cases r <;> decide, hr⟩
    cases e : v.opzegging.wegen with
    | nil => rw [e] at m; cases m
    | cons => rfl
  have s : v.opzegging.stand v.feiten ≠ .nietRechtsgeldig := by
    simp only [Werkgeversopzegging.stand, ne, Bool.false_and]
    split <;> simp
  have n : Vernietigingsonderdeel.a ∉ v.onderdelen := by
    simp only [Vernietigingsgeval.onderdelen]
    split
    · simp
    · simp [Vernietigingsgeval.valtOnder, s]
  exact n

/-- **Bij een opzegverbod staan beide wegen open.** Is een zieke werknemer met onterechte toestemming om een reorganisatie ontslagen, dan kan hij de opzegging laten vernietigen of herstel vragen. Stemde hij in, dan is er geen van beide. -/
theorem art7_681_en_7_682_samen : let h : Herstelgeval := { voorbeeldHerstel (.vervallen (.maatregelen true true true 25)) with feiten := { ziekte := voorbeeldZiek ⟨2026, 8, 1⟩ } }; let v (h : Herstelgeval) : Vernietigingsgeval := { opzegging := h.opzegging, feiten := h.feiten }
    (v h).gevolgen = [.vernietiging, .billijkeVergoeding] ∧ h.gevolgen 1 = [.herstel] ∧
    (let i := { h with opzegging := { h.opzegging with toestemming671a := false, instemming := some { dagtekening := h.opzegging.geval.op } } }; (v i).gevolgen = [] ∧ [1, 2, 3].map (i.gevolgen ·) = [[], [], []]) := by decide +kernel

/-! ## Een heel lang contract (art. 7:684) -/

/-- Art. 7:684 lid 1: is de overeenkomst aangegaan "voor langer dan vijf jaren of voor de duur van het leven van een bepaalde persoon"? `voorLeven`: dat laatste. -/
@[artikel "7:684" 1]
def Arbeidscontract.langerDanVijfJaar (d : Arbeidscontract) (voorLeven : Bool) : Bool := (voorLeven && d.bepaaldeTijd) || match d.duur with
  | .totEnMet l => decide (maandenVanaf d.ingang 60 < l)
  | _ => false

/-- Art. 7:684 lid 1: de laatste dag van de overeenkomst als op dag `op` op grond van dit artikel wordt opgezegd; `none`: dat kan niet. Alleen de werknemer kan dit, "van het tijdstip waarop vijf jaren sedert haar aanvang zijn verlopen", met zes maanden. Stond het einde al vast (`Eindegeval.vaststaandEinde`), dan duurt de overeenkomst niet langer, en was zij op dag `op` al geëindigd, dan valt er niets op te zeggen.
`tegen`: de dag waartegen hij nu opzegt; is het contract alleen door deze opzegging tegen die dag beëindigd, dan is dat geen einde dat al vaststond. -/
@[artikel "7:684" 1, artikel "7:672" 1]
def Eindegeval.eindeVolgens684 (g : Eindegeval) (voorLeven : Bool) (door : Arbeidspartij) (op : Dag) (dag : Option Opzegdagafspraak := none) (tegen : Option Dag := none) : Option Dag :=
  let vast := Eindegeval.vaststaandEinde { g with dienst := { g.dienst with andersGeeindigd := g.dienst.andersGeeindigd.filter (tegen != some ·) } }
  if door == .werknemer && g.dienst.langerDanVijfJaar voorLeven && decide (maandenVanaf g.dienst.ingang 60 < op) && vast.all (op ≤ ·) then
    let e := (geldendeOpzegdag dag).eersteVanaf (termijnEindeMaanden op 6)
    some (vast.elim e (min e))
  else none

/-- Art. 7:684 lid 2: hoe dwingend dit artikel is. Het noemt geen gevolg; een nadelig beding is dus vernietigbaar. -/
@[artikel "7:684" 2]
def art7_684_lid2_dwang : Arbeidsdwang := .nooitTenNadele

/-- Art. 7:684 met 7:672 lid 11 en 12 en 7:677 lid 4: wat de opzegger betaalt als een contract dat niet tussentijds kan worden opgezegd, voortijdig wordt opgezegd. Mag de werknemer op grond van art. 7:684 opzeggen, dan kost te vroeg vertrekken hem het loon tot de dag waarop hij weg kon (lezing 8), en kan de rechter dat matigen zoals bij art. 7:672 lid 12. Is hij volgens art. 7:677 lid 4 minder verschuldigd, dan blijft het daarbij: art. 7:684 geeft hem een recht erbij en maakt hem niet slechter af. In alle andere gevallen geldt art. 7:677 lid 4. `none`: het bedrag is onbekend. -/
@[artikel "7:684" 1, artikel "7:677" 4, artikel "7:672" 11, artikel "7:672" 12]
def Staandevoetzaak.vergoedingMet684 (z : Staandevoetzaak) (voorLeven : Bool) (billijk : Option Nat) : Option Nat :=
  let g := z.geldendeHandeling.geval
  match (g.duurMetAow.geval g.op).eindeVolgens684 voorLeven z.handeling.geval.door z.handeling.geval.op z.handeling.geval.dag (some z.handeling.tegen) with
  | some e => if z.inStrijd then
      (z.loonTot (some e)).map fun v => let n := billijk.elim v (gematigdTot v (z.handeling.bodem (inGeldVastgesteld z.loon))); (z.vergoedingLid4 billijk).elim n (min n)
    else some 0
  | none => z.vergoedingLid4 billijk

/-- **Na vijf jaar kan een werknemer altijd weg, ook uit een contract van acht jaar zonder opzegmogelijkheid.** Van een contract vanaf 1 januari 2021 kan hij vanaf 1 januari 2026 af, met zes maanden en tegen het einde van de maand. De werkgever kan dat niet. Een contract van precies vijf jaar valt er niet onder, een dag langer wel, en een contract voor het leven altijd. -/
theorem art7_684_lid1 : let c (l : Datum) : Arbeidscontract := { ingang := Datum.nr ⟨2021, 1, 1⟩, duur := .totEnMet l.nr }; let e (d : Arbeidscontract) (leven : Bool) (p : Arbeidspartij) (op : Datum) := (Eindegeval.eindeVolgens684 { dienst := d } leven p op.nr).map Kalender.datumVan
    let acht := c ⟨2028, 12, 31⟩; let leven : Arbeidscontract := { ingang := Datum.nr ⟨2021, 1, 1⟩, duur := .nietKalender true none }
    e acht false .werknemer ⟨2025, 12, 31⟩ = none ∧ e acht false .werknemer ⟨2026, 1, 1⟩ = some ⟨2026, 7, 31⟩ ∧ e acht false .werknemer ⟨2026, 1, 31⟩ = some ⟨2026, 7, 31⟩ ∧ e acht false .werkgever ⟨2026, 1, 1⟩ = none ∧ e acht false .werknemer ⟨2028, 10, 1⟩ = some ⟨2028, 12, 31⟩ ∧
    (c ⟨2025, 12, 31⟩).langerDanVijfJaar false = false ∧ (c ⟨2026, 1, 1⟩).langerDanVijfJaar false = true ∧ e leven true .werknemer ⟨2026, 1, 1⟩ = some ⟨2026, 7, 31⟩ ∧ e leven true .werknemer ⟨2025, 12, 31⟩ = none ∧ e leven false .werknemer ⟨2026, 1, 1⟩ = none ∧
    ({ ingang := Datum.nr ⟨2021, 1, 1⟩ } : Arbeidscontract).langerDanVijfJaar true = false ∧ ((Eindegeval.eindeVolgens684 { dienst := acht } false .werknemer (Datum.nr ⟨2026, 1, 1⟩) (some { soort := .elkeDag })).map Kalender.datumVan) = some ⟨2026, 7, 1⟩ := by decide +kernel

/-- **Wie al weg moet op 31 mei, rekt zijn contract niet door zelf ook op te zeggen.** Zegt hij op 1 februari 2026 op, dan blijft 31 mei de laatste dag, en niet 31 augustus. Zegt hij zelf op tegen 31 mei, dan is dat geen einde dat al vaststond, en had hij tot 31 augustus moeten wachten. Een contract dat al is afgelopen, kan niet meer worden opgezegd; op de laatste dag kan het nog, maar eindigt het toch die dag.
Moet een tijdelijk contract worden opgezegd om te eindigen (art. 7:667 lid 2), dan is de afgesproken dag geen grens. -/
theorem art7_684_afgelopen : let d : Arbeidscontract := { ingang := Datum.nr ⟨2021, 1, 1⟩, duur := .totEnMet (Datum.nr ⟨2028, 12, 31⟩) }; let eind := Datum.nr ⟨2028, 12, 31⟩; let mei := Datum.nr ⟨2026, 5, 31⟩; let feb := Datum.nr ⟨2026, 2, 1⟩
    let e (a : Option Dag) (op : Dag) (tegen : Option Dag) := Eindegeval.eindeVolgens684 { dienst := { d with andersGeeindigd := a } } false .werknemer op none tegen
    e (some mei) feb none = some mei ∧ e (some mei) feb (some (mei - 1)) = some mei ∧ e (some mei) feb (some mei) = some (Datum.nr ⟨2026, 8, 31⟩) ∧ e (some mei) mei none = some mei ∧ e (some mei) (mei + 1) none = none ∧ e none eind none = some eind ∧ e none (eind + 1) none = none ∧
    Eindegeval.eindeVolgens684 { dienst := d, vereiste := { schriftelijkBepaald := true } } false .werknemer (Datum.nr ⟨2028, 10, 1⟩) = some (Datum.nr ⟨2029, 4, 30⟩) := by decide +kernel

/-- **Art. 7:684 is de uitzondering op art. 7:667 lid 3, en wie dan een dag te vroeg gaat, betaalt een dag loon.** Zonder afspraak op papier kan niemand een contract van acht jaar tussentijds opzeggen; na vijf jaar kan de werknemer dat toch. Zegt hij op 15 januari 2026 op, dan kan hij op 31 juli weg. Gaat hij op 30 juli, dan is hij € 100 verschuldigd.
Gaat hij meteen, dan betaalt hij ruim zes maanden loon, en de rechter kan dat verlagen tot drie. De werkgever die hetzelfde doet, en de werknemer die nog geen vijf jaar in dienst is, betalen het loon tot het einde van het contract. Was het contract al beëindigd tegen 31 mei, dan telt het loon niet verder dan die dag. Bij een contract voor het leven is het bedrag dankzij dit artikel bekend. -/
theorem art7_684_en_7_667_lid3 : let d (i : Datum) : Arbeidscontract := { ingang := i.nr, duur := .totEnMet (Datum.nr ⟨2028, 12, 31⟩) }; let juli := Datum.nr ⟨2026, 7, 31⟩; let op := Datum.nr ⟨2026, 1, 15⟩; let oud := d ⟨2021, 1, 1⟩; let nieuw := d ⟨2021, 2, 1⟩
    let z (d : Arbeidscontract) (p : Arbeidspartij) (tegen : Dag) : Staandevoetzaak := { voorbeeldStaandeVoet p d false with handeling := { geval := { op := op, door := p, duur := { einde := { dienst := d } } }, tegen := tegen } }; let b (z : Staandevoetzaak) := z.vergoedingMet684 false
    oud.opzegbaarTegen juli = false ∧ b (z oud .werknemer juli) none = some 0 ∧ b (z oud .werknemer (juli - 1)) none = some (10000 * loonnoemer) ∧ b (z oud .werknemer (juli - 1)) (some 0) = some (10000 * loonnoemer) ∧ (z oud .werknemer (juli - 1)).vergoedingLid4 none = some (9000000 * loonnoemer) ∧
    b (z oud .werknemer op) none = some (2020000 * loonnoemer) ∧ b (z oud .werknemer op) (some 0) = some (930000 * loonnoemer) ∧ b (z oud .werkgever juli) none = (z oud .werkgever juli).vergoedingLid4 none ∧ b (z nieuw .werknemer juli) none = some (8990000 * loonnoemer) ∧
    b { z oud .werknemer op with handeling := { (z oud .werknemer op).handeling with staandeVoet := some ⟨true, true, true⟩ } } none = some 0 ∧
    (let mei := Datum.nr ⟨2026, 5, 31⟩; b (z { oud with andersGeeindigd := some mei } .werknemer (mei - 1)) none = some (10000 * loonnoemer)) ∧
    (let leven := z { ingang := Datum.nr ⟨2021, 1, 1⟩, duur := .nietKalender true none } .werknemer (juli - 1); leven.vergoedingMet684 true none = some (10000 * loonnoemer) ∧ leven.vergoedingMet684 false none = none) := by decide +kernel

/-- **Het recht om na vijf jaar op te zeggen kost de werknemer nooit iets extra.** Wat hij betaalt, is in geen enkel geval meer dan wat art. 7:677 lid 4 hem zonder dat recht liet betalen. -/
theorem art7_684_nooitSlechter (z : Staandevoetzaak) (voorLeven : Bool) (billijk : Option Nat) (w : Nat) (h : z.vergoedingLid4 billijk = some w) : ∃ v, z.vergoedingMet684 voorLeven billijk = some v ∧ v ≤ w := by
  simp only [Staandevoetzaak.vergoedingMet684]
  split
  · split
    · simp only [Staandevoetzaak.loonTot, Option.map_some, h, Option.elim_some]
      exact ⟨_, rfl, Nat.min_le_right ..⟩
    · exact ⟨0, rfl, Nat.zero_le _⟩
  · exact ⟨w, h, Nat.le_refl w⟩

/-- **Staat in een contract van acht jaar dat het moet worden opgezegd, dan kost een dag te vroeg vertrekken nog steeds een dag loon.** Het contract loopt tot en met 31 december 2028 en de werknemer zegt op 1 oktober op tegen 30 december. Volgens art. 7:684 had hij pas op 30 april 2029 weg gekund, maar tegen 31 december kon hij ook gewoon opzeggen. Hij betaalt € 100 en geen € 12.500. -/
theorem art7_684_opzegvereiste : let c : Eindegeval := { dienst := { ingang := Datum.nr ⟨2021, 1, 1⟩, duur := .totEnMet (Datum.nr ⟨2028, 12, 31⟩) }, vereiste := { schriftelijkBepaald := true } }; let op := Datum.nr ⟨2028, 10, 1⟩; let tegen := Datum.nr ⟨2028, 12, 30⟩; let apr := Datum.nr ⟨2029, 4, 30⟩
    let z : Staandevoetzaak := { handeling := { geval := { op := op, door := .werknemer, duur := { einde := c } }, tegen := tegen }, loon := [(.geld, 310000)] }
    c.eindeVolgens684 false .werknemer op none (some tegen) = some apr ∧ z.loonTot (some apr) = some (1250000 * loonnoemer) ∧ z.vergoedingMet684 false none = some (10000 * loonnoemer) ∧ z.vergoedingLid4 none = some (10000 * loonnoemer) := by decide +kernel

/-- **Een werknemer kan zich niet voor langer dan vijf jaar vastleggen.** Een beding dat hem dit recht ontneemt, kan hij vernietigen; een kortere termijn mag wel. -/
theorem art7_684_lid2 (b : Afspraakbron) : art7_684_lid2_dwang.beding b true = .vernietigbaar ∧ art7_684_lid2_dwang.beding b false = .geldig := by cases b <;> decide

end Wetgeving.BurgerlijkWetboek
