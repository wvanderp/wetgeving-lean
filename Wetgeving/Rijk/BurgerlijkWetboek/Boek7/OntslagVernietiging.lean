import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidOntbinding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.OntslagStaandeVoet
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Transitievergoeding

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 9: wat de werknemer tegen een ontslag kan doen (art. 7:681 tot en met 7:684)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Art. 7:681 gaat over een opzegging die niet had gemogen: de rechter kan haar vernietigen of een billijke vergoeding toekennen. Art. 7:682 gaat over een opzegging die op zichzelf geldt, maar waarvoor geen goede grond was: de rechter kan de werkgever veroordelen tot herstel, of een vergoeding toekennen.
Binnen welke tijd de werknemer moet komen, staat in art. 7:686a lid 4 (`OntslagProcedure.lean`). Een vernietiging bij een contract dat niet tussentijds kan worden opgezegd, staat ook in art. 7:677 lid 4 (`OntslagStaandeVoet.lean`).

**Lezingen.**
1. *Vernietigen of vergoeden (7:681 lid 1, 7:682 en 7:683 lid 3).* De rechter kiest een van beide, uit wat de werknemer vraagt. De vergoeding van art. 7:682 lid 7 staat daar los van.
2. *Een opzegging die wordt geacht niet te hebben plaatsgevonden (7:671 lid 4).* Daar valt niets te vernietigen of te herstellen.
3. *In strijd met artikel 670 (7:681 lid 1 onder b).* Ook de toepassing van art. 7:670a telt mee: een verbod dat daardoor niet geldt, is niet geschonden. Zegt een andere wet zelf dat de opzegging nietig is, zoals art. 3 lid 13 Wet medezeggenschap op scholen, dan is zij dat zonder verzoek; de werknemer kan dan ook om een vergoeding vragen.
4. *Binnen 26 weken (7:681 lid 1 onder d en e, 7:682 lid 4 en 5).* Van de dag van de opzegging of van de beschikking, die dag inbegrepen, tot en met 182 dagen later. De Algemene termijnenwet verlengt dit niet: het is langer dan twaalf weken. Andere lezing: tellen vanaf het einde van de overeenkomst.
5. *In strijd met lid 1 (7:682 lid 1 onder b).* Lid 1 onder a noemt onderdeel a en b, lid 1 onder b alleen onderdeel a. Dat verschil betekent alleen iets als "artikel 669, lid 1" hier op herplaatsing ziet. Was de werknemer niet langdurig ziek en mislukt herstel door de werkgever, dan geeft onderdeel b geen vergoeding.
   Andere lezing: lid 1 eist ook een redelijke grond, zodat elke schending van lid 3 ook een schending van lid 1 is.
6. *Voorzieningen (7:682 lid 6).* Zij zijn nodig als er een onderbreking is, dus als de overeenkomst later wordt hersteld dan op de dag na haar einde. Eerder dan het einde kan niet.
7. *Het tijdstip van het einde (7:683 lid 5 en 6).* Niet voor de dag van de beslissing in beroep, want tot die dag liep de overeenkomst. Bij lid 5 is de rechter niet aan de opzegtermijn van art. 7:671b lid 9 gebonden; alleen "ten aanzien van de toekenning van een vergoeding" gelden die artikelen. Andere lezing: ook een eerdere dag kan.
8. *Langer dan vijf jaren (7:684).* Een contract van precies vijf jaar valt er niet onder, en een project zonder einddatum ook niet. De zes maanden zijn de termijn; tegen welke dag, zegt art. 7:672 lid 1. Andere lezing: na zes maanden eindigt de overeenkomst op de dag zelf.
9. *In strijd met artikel 669 (7:682 lid 2 en 3).* Wie terecht op staande voet opzegt, doet dat op grond van art. 7:677 lid 1 en heeft art. 7:669 niet nodig. Instemming van de werknemer neemt de eis van een redelijke grond niet weg: art. 7:682 lid 2 en 3 kijken alleen naar wat voor werknemer het is. Andere lezing: wie instemde, kan geen herstel vragen.

**Invoer.** De oordelen van de rechter. Of een onderscheid verboden is: art. 7:646, 7:648 en 7:649 staan nog niet in Lean. De ministeriële regels van art. 7:682a: de Ontslagregeling staat niet in Lean; hier staat alleen waar zij op aangrijpen. Of de werkgever een uitzendwerkgever is, volgt uit `art7_690_uitzendovereenkomst`.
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

/-- Een regel over het maken van onderscheid. -/
@[artikel "7:681" 1]
inductive Onderscheidsregel where
  /-- Art. 7:646: mannen en vrouwen. -/
  | bw646
  /-- Art. 7:648: arbeidsduur. -/
  | bw648
  /-- Art. 7:649: bepaalde of onbepaalde tijd. Lid 5 zondert de uitzendovereenkomst uit. -/
  | bw649
  /-- Art. 5 lid 1 onder c Algemene wet gelijke behandeling: het beëindigen van een arbeidsverhouding. Art. 8 van die wet verklaart art. 7:681 van overeenkomstige toepassing. -/
  | awgb5
  /-- "enig ander verbod op onderscheid". -/
  | anderVerbod
  /-- Een regel die geen verbod op onderscheid is, zoals een gedragscode van het bedrijf. -/
  | geenVerbod
  deriving DecidableEq, Repr

vereist AlgemeneWetGelijkeBehandeling art "5" lid 1 voor Onderscheidsregel omdat "art. 7:681 lid 1 onder c: geen onderscheid bij het beëindigen van een arbeidsverhouding"
vereist AlgemeneWetGelijkeBehandeling art "8" voor Onderscheidsregel omdat "verklaart art. 7:681 van overeenkomstige toepassing"

/-- Hoe een opzegging met zo'n regel te maken heeft (art. 7:681 lid 1 onder c). -/
@[artikel "7:681" 1]
inductive Onderscheidsverband where
  /-- De opzegging is "in strijd met" de regel. -/
  | inStrijd
  /-- De werknemer deed er "in of buiten rechte een beroep" op. -/
  | beroepGedaan
  /-- Hij heeft "ter zake bijstand … verleend", bijvoorbeeld aan een collega. -/
  | bijstandVerleend
  deriving DecidableEq, Repr

/-- Art. 7:681 lid 1 onder c: raakt dit de opzegging? Elk verband met een verbod telt. De uitzendovereenkomst valt buiten art. 7:649 (lid 5 van dat artikel). -/
@[artikel "7:681" 1]
def Onderscheidsregel.beschermt (r : Onderscheidsregel) (uitzend : Bool) : Bool := match r with
  | .geenVerbod => false
  | .bw649 => !uitzend
  | _ => true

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
  /-- Onderdeel c: met welke regels over onderscheid zij te maken heeft, en hoe. -/
  onderscheid : List (Onderscheidsverband × Onderscheidsregel) := []
  /-- Het is "een werkgever als bedoeld in artikel 690". -/
  uitzend : Bool := false
  herbezetting : Option Herbezetting := none
  deriving DecidableEq, Repr

/-- De dag van de opzegging. -/
@[artikel "7:681" 1]
def Vernietigingsgeval.op (v : Vernietigingsgeval) : Dag := v.opzegging.geval.op

/-- Art. 7:681 lid 1 onder a tot en met e: doet dit onderdeel zich voor? -/
@[artikel "7:681" 1, artikel "7:670" 1, artikel "7:671" 1]
def Vernietigingsgeval.valtOnder (v : Vernietigingsgeval) : Vernietigingsonderdeel → Bool
  | .a => v.opzegging.stand v.feiten == .nietRechtsgeldig
  | .b => !(v.opzegging.verboden v.feiten).isEmpty
  | .c => v.onderscheid.any (·.2.beschermt v.uitzend)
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
@[artikel "7:681" 1, artikel "7:682" 1]
structure Ontslagverzoek where
  door : Arbeidspartij := .werknemer
  vraagt : List Ontslaggevolg
  deriving DecidableEq, Repr

/-- Art. 7:681 lid 1 en 7:682 lid 1 tot en met 5: kan de rechter dit gevolg uitspreken? Alleen "op verzoek van de werknemer", alleen wat hij vraagt, en alleen wat de wet in dit geval kent (`mogelijk`). Het is steeds één gevolg. -/
@[artikel "7:681" 1, artikel "7:682" 1, artikel "7:682" 2, artikel "7:682" 3, artikel "7:682" 4, artikel "7:682" 5]
def Ontslagverzoek.toewijsbaar (r : Ontslagverzoek) (mogelijk : List Ontslaggevolg) (g : Ontslaggevolg) : Bool := r.door == .werknemer && r.vraagt.contains g && mogelijk.contains g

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

/-- **Ontslag om geslacht, arbeidsduur of afkomst is verboden, en ontslag omdat iemand daarover klaagde of een collega hielp ook.** Dat geldt zelfs in de proeftijd en bij een ontslag met toestemming. Een uitzendkracht kan zich niet op art. 7:649 beroepen. -/
theorem art7_681_lid1_c (k : Onderscheidsverband) (r : Onderscheidsregel) : let w := voorbeeldVernietiging.opzegging; let proef := { w with geval := { w.geval with proeftijdTot := some w.geval.op } }
    let o (w : Werkgeversopzegging) (u : Bool) := ({ opzegging := w, onderscheid := [(k, r)], uitzend := u } : Vernietigingsgeval).onderdelen
    (o proef false = [.c] ↔ r ≠ .geenVerbod) ∧ (o { w with toestemming671a := true } false = [.c] ↔ r ≠ .geenVerbod) ∧ (o proef true = [.c] ↔ r ≠ .geenVerbod ∧ r ≠ .bw649) ∧ o proef true = (if r.beschermt true then [.c] else []) := by
  cases k <;> cases r <;> decide +kernel

/-- **Neemt de werkgever binnen 26 weken een ander aan, dan kan de ontslagen werknemer alsnog vernietiging vragen**, ook al was het ontslag zelf in orde. Voor een uitzendwerkgever geldt onderdeel e, voor een ander onderdeel d; nooit allebei. -/
theorem art7_681_lid1_d_e : let op := Datum.nr ⟨2026, 9, 1⟩; let v (u : Bool) (d : Dag) (w : Werkgelijkheid) (o : Ontslagomstandigheden) : List Vernietigingsonderdeel := ({ opzegging := voorbeeldOpgezegdMetToestemming o, uitzend := u, herbezetting := some { op := d, werk := w } } : Vernietigingsgeval).onderdelen
    let sluiting : Ontslagomstandigheden := .vervallen .eindeOnderneming
    v false (op + 182) .dezelfde sluiting = [.d] ∧ v true (op + 182) .dezelfde sluiting = [.e] ∧ v false (op + 183) .dezelfde sluiting = [] ∧ v true (op + 183) .dezelfde sluiting = [] ∧ v false op .vergelijkbaar sluiting = [] ∧ v true op .vergelijkbaar sluiting = [.e] ∧
    v false op .dezelfde (.langdurigZiek true ⟨26, 26⟩) = [] := by decide +kernel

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

/-- Art. 7:680a met 7:681: een looneis van de werknemer na deze opzegging. Zij steunt op de vernietigbaarheid als een onderdeel van art. 7:681 lid 1 zich voordoet; alleen dan kan de rechter haar op grond van art. 7:680a matigen. -/
@[artikel "7:680a", artikel "7:681" 1]
def Vernietigingsgeval.looneis (v : Vernietigingsgeval) (e : Loondoorbetalingseis) : Loondoorbetalingseis := { e with opVernietigbaarheid := !v.onderdelen.isEmpty }

/-- **Alleen de looneis na een vernietigbaar ontslag kan de rechter matigen.** Is er geen grond voor vernietiging, of was de opzegging er door het intrekken van de instemming nooit, dan houdt de werknemer recht op alles wat hem toekomt. -/
theorem art7_680a_en_7_681 (v : Vernietigingsgeval) (e : Loondoorbetalingseis) (b : Option Nat) (h : v.onderdelen = []) : (v.looneis e).teBetalen b = e.toewijsbaar ∧ (voorbeeldVernietiging.looneis e).teBetalen b = { e with opVernietigbaarheid := true }.teBetalen b := by
  have k : voorbeeldVernietiging.onderdelen = [.a] := by decide +kernel
  refine ⟨by cases b <;> simp [Vernietigingsgeval.looneis, Loondoorbetalingseis.teBetalen, h], by simp [Vernietigingsgeval.looneis, k]⟩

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

/-- Is herstel mogelijk? Lid 1 onder a: bij strijd met art. 7:669 lid 1 of lid 3 onder a of b. Lid 2 onder a: bij elke strijd met art. 7:669. Lid 3 kent geen herstel. -/
@[artikel "7:682" 1, artikel "7:682" 2, artikel "7:682" 3]
def Herstelgeval.herstelMogelijk (h : Herstelgeval) (lid : Nat) : Bool := h.gaatOverHem lid && match lid with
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

/-- **Is iemand ziek geworden door ernstig wangedrag van de werkgever, dan is er een billijke vergoeding, ook als het ontslag na twee jaar ziekte terecht is.** Bij een reorganisatie geeft onderdeel c die niet. -/
theorem art7_682_lid1_c : let ziek : Herstelgeval := { voorbeeldHerstel (.langdurigZiek true ⟨26, 26⟩) with feiten := { ziekte := voorbeeldZiek ⟨2024, 9, 1⟩ }, verwijtWerkgever := true }
    ziek.strijdMet669 = false ∧ ziek.gevolgen 1 = [.billijkeVergoeding] ∧ { ziek with verwijtWerkgever := false }.gevolgen 1 = [] ∧ { voorbeeldHerstel (.vervallen .eindeOnderneming) with verwijtWerkgever := true }.gevolgen 1 = [] := by decide +kernel

/-- **Noemt de werkgever geen enkele grond, dan is herstel mogelijk**: art. 7:669 lid 1 eist er een. Er is dan geen grond van lid 3 die niet klopt, en geen ontslag wegens langdurige ziekte of een combinatie. Lid 7 geeft alleen zijn eigen vergoeding, geen billijke vergoeding. -/
theorem art7_682_zonderGrond : let h : Herstelgeval := { opzegging := { voorbeeldVernietiging.opzegging with toestemming671a := true }, verwijtWerkgever := true }
    h.gevolgen 1 = [.herstel] ∧ h.strijdMetLid1 = true ∧ h.strijdMetLid3 [.a, .b] = false ∧ [RedelijkeOntslaggrond.a, .b, .i].map h.opGrond = [false, false, false] ∧
    (let b : Herstelgeval := { opzegging := { voorbeeldVernietiging.opzegging with geestelijkAmbt := true }, verwijtWerkgever := true }; b.gaatOverHem 7 = true ∧ b.gevolgen 7 = [] ∧ b.gevolgen 3 = [.billijkeVergoeding]) := by decide +kernel

/-- Een werknemer die zonder toestemming is ontslagen om deze omstandigheden: een hulp in de huishouding, een leraar, een bestuurder of een geestelijke. -/
def voorbeeldHerstelZonder (route : OpzegrouteZonderInstemming) (o : Ontslagomstandigheden) : Herstelgeval :=
  let w : Werkgeversopzegging := { geval := { op := Datum.nr ⟨2026, 9, 1⟩, grond := some o } }
  { opzegging := match route with
    | .huishouden => { w with huis := some { dagenPerWeek := 3, taken := [.huishouden] } }
    | .grondslag => { w with school := some { wet := some .primair } }
    | .bestuurder => { w with bestuurder := .vanRechtspersoon .beslotenVennootschap }
    | .geestelijkAmbt => { w with geestelijkAmbt := true }
    | _ => w }

/-- **Een huishoudelijke hulp en een leraar kunnen hun baan terugkrijgen, een bestuurder en een geestelijke niet: die krijgen geld.** Was het ontslag terecht maar schoot de werkgever ernstig tekort, dan krijgen zij alle vier een billijke vergoeding. Elk valt onder zijn eigen lid. -/
theorem art7_682_lid2_lid3 : let g (r : OpzegrouteZonderInstemming) (grond verwijt : Bool) := [1, 2, 3].map ({ voorbeeldHerstelZonder r (.verstoord true grond) with verwijtWerkgever := verwijt }.gevolgen ·); let alle := [OpzegrouteZonderInstemming.huishouden, .grondslag, .bestuurder, .geestelijkAmbt]
    alle.map (g · false false) = [[[], [.herstel], []], [[], [.herstel], []], [[], [], [.billijkeVergoeding]], [[], [], [.billijkeVergoeding]]] ∧ alle.map (g · true false) = List.replicate 4 [[], [], []] ∧
    alle.map (g · true true) = [[[], [.billijkeVergoeding], []], [[], [.billijkeVergoeding], []], [[], [], [.billijkeVergoeding]], [[], [], [.billijkeVergoeding]]] ∧ g .huishouden false true = [[], [.herstel, .billijkeVergoeding], []] ∧
    g .dringendeReden false true = [[], [], []] := by decide +kernel

/-- **Ook een huishoudelijke hulp kan op staande voet weg zonder dat zij haar baan terugkrijgt**, als er een dringende reden was. Was die er niet, dan is herstel mogelijk. -/
theorem art7_682_lid2_staandeVoet : let g (reden : Bool) := let h := voorbeeldHerstelZonder .huishouden (.verwijtbaar true false); { h with opzegging := { h.opzegging with geval := { h.opzegging.geval with staandeVoet := some ⟨reden, true, true⟩ } } }.gevolgen 2
    g true = [] ∧ g false = [.herstel] := by decide +kernel

/-- **Art. 7:682 lid 7**: kan de rechter deze extra vergoeding toekennen? Alleen als is opgezegd om een combinatie van gronden, en "ten hoogste de helft van de transitievergoeding, bedoeld in artikel 673, lid 2" (`Transitiegeval.hoogstensHelftTransitie`). In centen. -/
@[artikel "7:682" 7]
def Herstelgeval.lid7Mogelijk (h : Herstelgeval) (t : Transitiegeval) (bedrag : Nat) : Bool := bedrag == 0 || (h.gaatOverHem 7 && h.opGrond .i && t.hoogstensHelftTransitie bedrag)

/-- **Een bestuurder die om een optelsom van gronden wordt ontslagen, kan de helft van de transitievergoeding extra krijgen.** Dat geldt ook voor de huishoudelijke hulp, de leraar en de geestelijke, maar niet voor wie met toestemming is ontslagen. Bij € 12.000 is het hoogstens € 6.000. -/
theorem art7_682_lid7 : let t := voorbeeldTransitie voorbeeldTransitiedeel; let i : Ontslagomstandigheden := .combinatie [.d, .g] true; let m (h : Herstelgeval) := h.lid7Mogelijk t
    [OpzegrouteZonderInstemming.huishouden, .bestuurder, .geestelijkAmbt, .grondslag, .dringendeReden].map (fun r => m (voorbeeldHerstelZonder r i) 600000) = [true, true, true, true, false] ∧ m (voorbeeldHerstelZonder .bestuurder i) 600001 = false ∧
    m (voorbeeldHerstelZonder .bestuurder (.verstoord true true)) 1 = false ∧ m (voorbeeldHerstel i) 1 = false ∧ m (voorbeeldHerstel i) 0 = true := by decide +kernel

/-- **De rechter die ontbindt en de rechter die achteraf oordeelt, hebben bij een combinatie van gronden dezelfde bovengrens** (art. 7:671b lid 8 en 7:682 lid 7). -/
theorem art7_682_lid7_en_7_671b (h : Herstelgeval) (t : Transitiegeval) (b : Nat) (x : Bedragbreuk) (g : h.gaatOverHem 7 = true) (i : h.opGrond .i = true) (hx : t.lid2Bedrag = some x) (hn : 0 < x.2) : h.lid7Mogelijk t b = art7_671b_lid8_mogelijk .i (x.1 / x.2) b := by
  rw [art7_671b_lid8_en_7_673 t b x hx hn]
  by_cases k : b = 0 <;> simp [Herstelgeval.lid7Mogelijk, Transitiegeval.hoogstensHelftTransitie, g, i, k, hx]

/-! ## Herstel na een ontbinding, en hoe wordt hersteld (art. 7:682 lid 4, 5, 6 en 8) -/

/-- Art. 7:682 lid 4 en 5: wat de kantonrechter kan doen als de overeenkomst is ontbonden op grond a en een ander binnen 26 weken na de datum van de beschikking het werk krijgt. Lid 4 geldt voor een gewone werkgever, lid 5 voor een uitzendwerkgever. -/
@[artikel "7:682" 4, artikel "7:682" 5]
def Werkgeversontbinding.gevolgenNaHerbezetting (v : Werkgeversontbinding) (uitzend : Bool) (h : Herbezetting) (lid : Nat) : List Ontslaggevolg :=
  if lid == (if uitzend then 5 else 4) && h.gepasseerd uitzend (some v.grond) v.zaak.dagtekening then [.herstel, .billijkeVergoeding] else []

/-- **Ook na een ontbinding wegens een reorganisatie heeft de werknemer 26 weken voorrang**, geteld vanaf de beschikking en niet vanaf het einde van de overeenkomst. Hier is niet vernietiging maar herstel mogelijk. Na een ontbinding om een conflict geldt dit niet. -/
theorem art7_682_lid4_lid5 : let d := Datum.nr ⟨2026, 9, 1⟩; let g (o : Ontslagomstandigheden) (u : Bool) (op : Dag) (w : Werkgelijkheid) := [1, 2, 3, 4, 5].map ((voorbeeldOntbinding o).gevolgenNaHerbezetting u { op := op, werk := w } ·); let a : Ontslagomstandigheden := .vervallen .eindeOnderneming
    g a false (d + 182) .dezelfde = [[], [], [], [.herstel, .billijkeVergoeding], []] ∧ g a true (d + 182) .vergelijkbaar = [[], [], [], [], [.herstel, .billijkeVergoeding]] ∧ g a false (d + 183) .dezelfde = List.replicate 5 [] ∧ g a true (d + 183) .dezelfde = List.replicate 5 [] ∧
    g a false d .vergelijkbaar = List.replicate 5 [] ∧ g (.verstoord true true) false d .dezelfde = List.replicate 5 [] := by decide +kernel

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

/-- **Ontslag in strijd met art. 7:671 en ontslag zonder goede grond zijn twee verschillende wegen.** Gaat een van de leden 1, 2, 3 en 7 van art. 7:682 over de werknemer, dan had de werkgever een van de gevallen van art. 7:671 lid 1, en is art. 7:681 lid 1 onder a dicht. -/
theorem art7_681_onderA_en_7_682 (v : Vernietigingsgeval) (h : Herstelgeval) (ho : h.opzegging = v.opzegging) (lid : Nat) (k : h.gaatOverHem lid = true) : Vernietigingsonderdeel.a ∉ v.onderdelen ∧ (Vernietigingsonderdeel.a ∈ v.onderdelen → h.gevolgen lid = []) := by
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
  exact ⟨n, fun h => absurd h n⟩

/-- **Bij een opzegverbod staan beide wegen open.** Is een zieke werknemer met onterechte toestemming om een reorganisatie ontslagen, dan kan hij de opzegging laten vernietigen of herstel vragen. Stemde hij in, dan is er geen van beide. -/
theorem art7_681_en_7_682_samen : let h : Herstelgeval := { voorbeeldHerstel (.vervallen (.maatregelen true true true 25)) with feiten := { ziekte := voorbeeldZiek ⟨2026, 8, 1⟩ } }; let v (h : Herstelgeval) : Vernietigingsgeval := { opzegging := h.opzegging, feiten := h.feiten }
    (v h).gevolgen = [.vernietiging, .billijkeVergoeding] ∧ h.gevolgen 1 = [.herstel] ∧
    (let i := { h with opzegging := { h.opzegging with toestemming671a := false, instemming := some { dagtekening := h.opzegging.geval.op } } }; (v i).gevolgen = [] ∧ [1, 2, 3].map (i.gevolgen ·) = [[], [], []]) := by decide +kernel

/-! ## Hoger beroep en cassatie (art. 7:683) -/

/-- Wat de rechter in een ontslagzaak besliste. -/
@[artikel "7:683" 1, artikel "7:683" 2]
inductive Ontslagbeschikking where
  /-- Ontbinding op grond van art. 7:671b (verzoek van de werkgever) of 7:671c (van de werknemer). -/
  | ontbinding (opVerzoekVan : Arbeidspartij)
  /-- Vernietiging van de opzegging op grond van art. 7:677 lid 4 of 7:681. -/
  | vernietiging
  /-- Herstel op grond van art. 7:682. -/
  | herstel
  /-- Iets anders, zoals alleen een vergoeding. -/
  | ander
  deriving DecidableEq, Repr

vereist WetboekVanBurgerlijkeRechtsvordering art "360" lid 1 voor Ontslagbeschikking omdat "de gewone regel bij een beschikking: hoger beroep schorst de werking, tenzij zij uitvoerbaar bij voorraad is verklaard"

/-- Art. 7:683 lid 1: schorst hoger beroep of cassatie de tenuitvoerlegging? Bij ontbinding, vernietiging en herstel nooit. Bij een andere beschikking geldt de gewone regel. -/
@[artikel "7:683" 1]
def Ontslagbeschikking.beroepSchorst (b : Ontslagbeschikking) (uitvoerbaarBijVoorraad : Bool) : Bool := match b with
  | .ontbinding _ | .vernietiging | .herstel => false
  | .ander => !uitvoerbaarBijVoorraad

/-- Waarover iemand in hoger beroep of cassatie wil. -/
@[artikel "7:683" 2]
inductive Beroepsonderwerp where
  /-- Dat er is ontbonden, of tegen welke dag. -/
  | einde
  /-- "de vergoeding, bedoeld in artikel 671c, lid 2 of lid 3". -/
  | vergoeding
  deriving DecidableEq, Repr

/-- Art. 7:683 lid 2: kan het beroep hierover gaan? Bij "een op verzoek van de werknemer toegewezen ontbinding" alleen over de vergoeding. -/
@[artikel "7:683" 2]
def Ontslagbeschikking.beroepMogelijkOver (b : Ontslagbeschikking) (o : Beroepsonderwerp) : Bool := b != .ontbinding .werknemer || o == .vergoeding

/-- **Wie in hoger beroep gaat, houdt het ontslag of de terugkeer daarmee niet tegen.** Moet de werkgever alleen een vergoeding betalen, dan hoeft dat tijdens het beroep niet, tenzij de rechter anders bepaalde. Kreeg de werknemer zelf ontbinding, dan kan het beroep alleen over geld gaan. -/
theorem art7_683_lid1_lid2 (p : Arbeidspartij) (u : Bool) : [Ontslagbeschikking.ontbinding p, .vernietiging, .herstel].map (·.beroepSchorst u) = [false, false, false] ∧ Ontslagbeschikking.ander.beroepSchorst false = true ∧ Ontslagbeschikking.ander.beroepSchorst true = false ∧
    ((Ontslagbeschikking.ontbinding p).beroepMogelijkOver .einde = true ↔ p = .werkgever) ∧ (Ontslagbeschikking.ontbinding p).beroepMogelijkOver .vergoeding = true ∧ Ontslagbeschikking.herstel.beroepMogelijkOver .einde = true := by
  cases p <;> cases u <;> decide

/-- Welke rechter oordeelt. -/
@[artikel "7:683" 3, artikel "7:683" 5, artikel "7:683" 6]
inductive Ontslaginstantie where
  | eersteAanleg
  /-- "in hoger beroep" -/
  | hogerBeroep
  /-- De Hoge Raad zelf. -/
  | cassatie
  /-- "na verwijzing in cassatie" -/
  | naVerwijzing
  deriving DecidableEq, Repr

/-- Wat de rechter in beroep van de eerdere beslissing vindt: wat daarbij "ten onrechte" is gebeurd. -/
@[artikel "7:683" 3, artikel "7:683" 5, artikel "7:683" 6]
inductive Beroepsoordeel where
  /-- De eerdere beslissing klopt. -/
  | juist
  /-- Ontbinding is ten onrechte toegewezen of afgewezen, op verzoek van deze partij. -/
  | ontbinding (opVerzoekVan : Arbeidspartij) (toegewezen : Bool)
  /-- Vernietiging van de opzegging is ten onrechte toegewezen of afgewezen. -/
  | vernietiging (toegewezen : Bool)
  /-- Herstel is ten onrechte toegewezen of afgewezen. -/
  | herstel (toegewezen : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:683 lid 3, 5 en 6: welk lid zegt wat er dan gebeurt? Bij een ontbinding op verzoek van de werknemer die ten onrechte is toegewezen geen: daarover is geen beroep mogelijk (lid 2). -/
@[artikel "7:683" 3, artikel "7:683" 5, artikel "7:683" 6]
def Beroepsoordeel.lid : Beroepsoordeel → Option Nat
  | .ontbinding .werkgever true | .vernietiging false | .herstel false => some 3
  | .ontbinding _ false => some 5
  | .vernietiging true | .herstel true => some 6
  | .juist | .ontbinding .werknemer true => none

/-- Wat de rechter in beroep over de arbeidsovereenkomst bepaalt. De vergoeding van lid 5 staat in `Werkgeversontbinding.inBeroep` en `Werknemersontbinding.inBeroep`. -/
@[artikel "7:683" 3, artikel "7:683" 4, artikel "7:683" 5, artikel "7:683" 6]
structure Beroepsuitspraak where
  /-- De dag van de beslissing in beroep. -/
  beslist : Dag
  herstel : Option Herstelveroordeling := none
  /-- De billijke vergoeding van lid 3, in centen. -/
  billijk : Nat := 0
  /-- "op welk tijdstip de arbeidsovereenkomst eindigt". -/
  eindigt : Option Dag := none
  deriving DecidableEq, Repr

/-- **Art. 7:683 lid 3 tot en met 6**: kan de rechter dit bepalen? Lid 3: herstel of een billijke vergoeding, niet allebei; herstel zoals in art. 7:682 lid 6 (lid 4). Lid 5 en 6: hij "bepaalt" een einde. `geeindigd`: de dag waarop de overeenkomst na de eerdere beslissing eindigde. -/
@[artikel "7:683" 3, artikel "7:683" 4, artikel "7:683" 5, artikel "7:683" 6]
def Beroepsuitspraak.mogelijk (u : Beroepsuitspraak) (i : Ontslaginstantie) (o : Beroepsoordeel) (geeindigd : Dag) : Bool := (i == .hogerBeroep || i == .naVerwijzing) && match o.lid with
  | some 3 => u.eindigt.isNone && match u.herstel with
    | some h => h.voldoet 1 geeindigd && u.billijk == 0
    | none => true
  | some _ => u.herstel.isNone && u.billijk == 0 && u.eindigt.any (u.beslist ≤ ·)
  | none => u.herstel.isNone && u.billijk == 0 && u.eindigt.isNone

/-- **Elke vergissing van de kantonrechter heeft haar eigen herstel.** Ten onrechte ontslagen: terug in dienst of geld. Ten onrechte in dienst gebleven: alsnog een einde. -/
theorem art7_683_welkLid (p : Arbeidspartij) : Beroepsoordeel.lid (.ontbinding .werkgever true) = some 3 ∧ Beroepsoordeel.lid (.vernietiging false) = some 3 ∧ Beroepsoordeel.lid (.herstel false) = some 3 ∧ Beroepsoordeel.lid (.ontbinding p false) = some 5 ∧
    Beroepsoordeel.lid (.vernietiging true) = some 6 ∧ Beroepsoordeel.lid (.herstel true) = some 6 ∧ Beroepsoordeel.lid (.ontbinding .werknemer true) = none ∧ Beroepsoordeel.juist.lid = none := by cases p <;> decide

/-- **In hoger beroep kan de rechter de opzegging niet meer vernietigen; hij kan de werkgever wel tot herstel veroordelen of geld toekennen.** Zit er tijd tussen het einde en het herstel, dan regelt hij de onderbreking. De Hoge Raad en de kantonrechter kunnen dit niet. -/
theorem art7_683_lid3_lid4 (o : Beroepsoordeel) (ho : o.lid = some 3) (i : Ontslaginstantie) (e d : Dag) : let m (i : Ontslaginstantie) (h : Option Herstelveroordeling) (b : Nat) (t : Option Dag) := ({ beslist := d, herstel := h, billijk := b, eindigt := t } : Beroepsuitspraak).mogelijk i o e
    let b := m .hogerBeroep; (b (some { vanaf := e + 2, voorzieningen := true }) 0 none = true ∧ b (some { vanaf := e + 2 }) 0 none = false ∧ b none 5000000 none = true ∧ b (some { vanaf := e + 1 }) 1 none = false ∧ b none 0 (some d) = false) ∧
    (m i none 1 none = true ↔ i = .hogerBeroep ∨ i = .naVerwijzing) := by
  have a : ¬ e + 2 ≤ e + 1 := Nat.not_succ_le_self (e + 1)
  have c : e ≤ e + 2 := Nat.le_add_right e 2
  cases i <;> simp [Beroepsuitspraak.mogelijk, ho, Herstelveroordeling.voldoet, a, c]

/-- **Had de werknemer niet terug gemogen of had de rechter moeten ontbinden, dan eindigt de overeenkomst alsnog, maar niet met terugwerkende kracht.** De rechter moet een dag noemen. -/
theorem art7_683_lid5_lid6 (o : Beroepsoordeel) (ho : o.lid = some 5 ∨ o.lid = some 6) (i : Ontslaginstantie) (e d : Dag) (h : Herstelveroordeling) (n : Nat) : let m (i : Ontslaginstantie) (u : Beroepsuitspraak) := u.mogelijk i o e
    m .hogerBeroep { beslist := d, eindigt := some (d + n) } = true ∧ m .naVerwijzing { beslist := d, eindigt := some d } = true ∧ m .hogerBeroep { beslist := d + 1, eindigt := some d } = false ∧ m .hogerBeroep { beslist := d } = false ∧
    m .hogerBeroep { beslist := d, eindigt := some d, herstel := some h } = false ∧ m .hogerBeroep { beslist := d, eindigt := some d, billijk := n + 1 } = false ∧ (m i { beslist := d, eindigt := some d } = true ↔ i = .hogerBeroep ∨ i = .naVerwijzing) := by
  rcases ho with ho | ho <;> cases i <;> simp [Beroepsuitspraak.mogelijk, ho]

/-- **Klopte de beslissing van de kantonrechter, dan verandert er in beroep niets**: geen herstel, geen vergoeding en geen ander einde. Ook op een ontbinding die de werknemer zelf vroeg, komt de rechter zo niet terug (lid 2). -/
theorem art7_683_geenLid (o : Beroepsoordeel) (ho : o.lid = none) (e d : Dag) (h : Herstelveroordeling) (n : Nat) : let m (u : Beroepsuitspraak) := u.mogelijk .hogerBeroep o e
    m { beslist := d } = true ∧ m { beslist := d, herstel := some h } = false ∧ m { beslist := d, billijk := n + 1 } = false ∧ m { beslist := d, eindigt := some d } = false := by simp [Beroepsuitspraak.mogelijk, ho]

/-- Art. 7:671b lid 8, 9 onder c en 10: zijn de vergoedingen van deze uitspraak toegestaan, los van de dag van het einde? -/
@[artikel "7:683" 5, artikel "7:671b" 8, artikel "7:671b" 9, artikel "7:671b" 10]
def Werkgeversontbinding.vergoedingenMogelijk (v : Werkgeversontbinding) (u : Ontbindingsuitspraak) : Bool :=
  let vast := !v.zaak.dienst.tussentijdsOpzegbaar
  v.zaak.billijkMogelijk u.billijk && art7_671b_lid8_mogelijk v.grond v.transitievergoeding u.combinatie && (u.loonvergoeding == 0 || (vast && v.zaak.binnenRestloon u.eindigt u.loonvergoeding)) &&
    (u.aanWerkgever == 0 || (vast && v.zaak.verwijtWerknemer && v.zaak.binnenRestloon u.eindigt u.aanWerkgever && u.loonvergoeding == 0 && u.billijk == 0))

/-- Art. 7:671c lid 2, 3 en 4: zijn de vergoedingen van deze uitspraak toegestaan, los van de dag van het einde? -/
@[artikel "7:683" 5, artikel "7:671c" 2, artikel "7:671c" 3, artikel "7:671c" 4]
def Werknemersontbinding.vergoedingenMogelijk (v : Werknemersontbinding) (u : Ontbindingsuitspraak) : Bool :=
  v.zaak.billijkMogelijk u.billijk && u.combinatie == 0 && (u.loonvergoeding == 0 || (!v.zaak.dienst.tussentijdsOpzegbaar && v.billijkVoorWerknemer && v.zaak.binnenRestloon u.eindigt u.loonvergoeding)) && (u.aanWerkgever == 0 || v.aanWerkgeverMogelijk u)

/-- **De regels voor de vergoeding zijn in beroep dezelfde als bij de kantonrechter.** Wat art. 7:671b en 7:671c toestaan, is steeds: het verzoek kan worden ingewilligd, de dag klopt, en de vergoedingen kloppen. -/
theorem art7_683_lid5_zelfdeVergoeding (v : Werkgeversontbinding) (w : Werknemersontbinding) (u : Ontbindingsuitspraak) : v.uitspraakMogelijk u = (v.inwilligbaar && v.zaak.eindeOpVerzoekWerkgever u.eindigt && v.vergoedingenMogelijk u) ∧
    w.uitspraakMogelijk u = (w.moetSnelEindigen && w.zaak.eindeMogelijk u.eindigt && w.vergoedingenMogelijk u) := by
  simp only [Werkgeversontbinding.uitspraakMogelijk, Werkgeversontbinding.vergoedingenMogelijk, Werknemersontbinding.uitspraakMogelijk, Werknemersontbinding.vergoedingenMogelijk, Bool.and_assoc, and_self]

/-- Art. 7:683 lid 5: kan de rechter in beroep op dag `beslist` zo ontbinden, als de kantonrechter het verzoek van de werkgever ten onrechte afwees? De dag kiest hij zelf, maar niet na een einde van rechtswege. -/
@[artikel "7:683" 5]
def Werkgeversontbinding.inBeroep (v : Werkgeversontbinding) (beslist : Dag) (u : Ontbindingsuitspraak) : Bool := v.inwilligbaar && ({ beslist := beslist, eindigt := some u.eindigt } : Beroepsuitspraak).mogelijk .hogerBeroep (.ontbinding .werkgever false) beslist &&
  v.zaak.uiterlijkEinde.all (u.eindigt ≤ ·) && v.vergoedingenMogelijk u

/-- Art. 7:683 lid 5: hetzelfde bij een verzoek van de werknemer. -/
@[artikel "7:683" 5]
def Werknemersontbinding.inBeroep (v : Werknemersontbinding) (beslist : Dag) (u : Ontbindingsuitspraak) : Bool := v.moetSnelEindigen && ({ beslist := beslist, eindigt := some u.eindigt } : Beroepsuitspraak).mogelijk .hogerBeroep (.ontbinding .werknemer false) beslist &&
  v.zaak.uiterlijkEinde.all (u.eindigt ≤ ·) && v.vergoedingenMogelijk u

/-- **Het hof hoeft geen opzegtermijn te rekenen, maar moet voor de vergoeding dezelfde regels volgen.** De kantonrechter kon alleen 30 november 2026 kiezen; het hof dat op 1 maart 2027 beslist, kan die dag of elke latere dag nemen. Een billijke vergoeding vraagt ook dan ernstig verwijt van de werkgever. -/
theorem art7_683_lid5_hof : let v := voorbeeldOntbinding (.verstoord true true); let d := Datum.nr ⟨2027, 3, 1⟩; let fout := { v with zaak := { v.zaak with verwijtWerkgever := true } }; let w : Werknemersontbinding := { zaak := voorbeeldZaak voorbeeldVast }
    v.uitspraakMogelijk { eindigt := d } = false ∧ v.inBeroep d { eindigt := d } = true ∧ v.inBeroep d { eindigt := d + 30 } = true ∧ v.inBeroep d { eindigt := d - 1 } = false ∧ v.inBeroep d { eindigt := d, billijk := 1 } = false ∧ fout.inBeroep d { eindigt := d, billijk := 1 } = true ∧
    (voorbeeldOntbinding (.verstoord true false)).inBeroep d { eindigt := d } = false ∧ w.inBeroep d { eindigt := d } = true ∧ w.inBeroep d { eindigt := d - 1 } = false ∧ w.inBeroep d { eindigt := d, billijk := 1 } = false ∧ { w with moetSnelEindigen := false }.inBeroep d { eindigt := d } = false ∧
    (let t := voorbeeldOntbinding (.verstoord true true) (voorbeeldTijdelijkContract []); let dec := Datum.nr ⟨2027, 12, 31⟩; t.inBeroep d { eindigt := dec } = true ∧ t.inBeroep d { eindigt := dec + 1 } = false ∧ ({ zaak := voorbeeldZaak (voorbeeldTijdelijkContract []) } : Werknemersontbinding).inBeroep d { eindigt := dec } = true ∧ ({ zaak := voorbeeldZaak (voorbeeldTijdelijkContract []) } : Werknemersontbinding).inBeroep d { eindigt := dec + 1 } = false) := by decide +kernel

/-! ## Een heel lang contract (art. 7:684) -/

/-- Art. 7:684 lid 1: is de overeenkomst aangegaan "voor langer dan vijf jaren of voor de duur van het leven van een bepaalde persoon"? `voorLeven`: dat laatste. -/
@[artikel "7:684" 1]
def Arbeidscontract.langerDanVijfJaar (d : Arbeidscontract) (voorLeven : Bool) : Bool := (voorLeven && d.bepaaldeTijd) || match d.duur with
  | .totEnMet l => decide (maandenVanaf d.ingang 60 < l)
  | _ => false

/-- Art. 7:684 lid 1: de laatste dag van de overeenkomst als op dag `op` op grond van dit artikel wordt opgezegd; `none`: dat kan niet. Alleen de werknemer kan dit, "van het tijdstip waarop vijf jaren sedert haar aanvang zijn verlopen", met zes maanden. Een contract dat eerder afloopt, duurt er niet langer door. -/
@[artikel "7:684" 1, artikel "7:672" 1]
def Arbeidscontract.eindeVolgens684 (d : Arbeidscontract) (voorLeven : Bool) (door : Arbeidspartij) (op : Dag) (dag : Option Opzegdagafspraak := none) : Option Dag :=
  if door == .werknemer && d.langerDanVijfJaar voorLeven && decide (maandenVanaf d.ingang 60 < op) then
    let e := (geldendeOpzegdag dag).eersteVanaf (termijnEindeMaanden op 6)
    some (min e (d.duur.laatste.getD e))
  else none

/-- Art. 7:684 lid 2: hoe dwingend dit artikel is. Het noemt geen gevolg; een nadelig beding is dus vernietigbaar. -/
@[artikel "7:684" 2]
def art7_684_lid2_dwang : Arbeidsdwang := .nooitTenNadele

/-- Art. 7:677 lid 4 met 7:684: wat de werknemer moet betalen als hij een contract voor bepaalde tijd voortijdig opzegt. Zegt hij op volgens art. 7:684, met de juiste termijn, dan is dat niets. `none`: het bedrag is onbekend, omdat het einde van het contract dat is. -/
@[artikel "7:684" 1, artikel "7:677" 4]
def Staandevoetzaak.vergoedingLid4Met684 (z : Staandevoetzaak) (voorLeven : Bool) (billijk : Option Nat) : Option Nat :=
  if (z.dienst.eindeVolgens684 voorLeven z.handeling.geval.door z.handeling.geval.op z.handeling.geval.dag).any (· ≤ z.handeling.tegen) then some 0 else z.vergoedingLid4 billijk

/-- **Na vijf jaar kan een werknemer altijd weg, ook uit een contract van acht jaar zonder opzegmogelijkheid.** Van een contract vanaf 1 januari 2021 kan hij vanaf 1 januari 2026 af, met zes maanden en tegen het einde van de maand. De werkgever kan dat niet. Een contract van precies vijf jaar valt er niet onder, een dag langer wel, en een contract voor het leven altijd. -/
theorem art7_684_lid1 : let c (l : Datum) : Arbeidscontract := { ingang := Datum.nr ⟨2021, 1, 1⟩, duur := .totEnMet l.nr }; let e (d : Arbeidscontract) (leven : Bool) (p : Arbeidspartij) (op : Datum) := (d.eindeVolgens684 leven p op.nr).map Kalender.datumVan
    let acht := c ⟨2028, 12, 31⟩; let leven : Arbeidscontract := { ingang := Datum.nr ⟨2021, 1, 1⟩, duur := .nietKalender true none }
    e acht false .werknemer ⟨2025, 12, 31⟩ = none ∧ e acht false .werknemer ⟨2026, 1, 1⟩ = some ⟨2026, 7, 31⟩ ∧ e acht false .werknemer ⟨2026, 1, 31⟩ = some ⟨2026, 7, 31⟩ ∧ e acht false .werkgever ⟨2026, 1, 1⟩ = none ∧ e acht false .werknemer ⟨2028, 10, 1⟩ = some ⟨2028, 12, 31⟩ ∧
    (c ⟨2025, 12, 31⟩).langerDanVijfJaar false = false ∧ (c ⟨2026, 1, 1⟩).langerDanVijfJaar false = true ∧ e leven true .werknemer ⟨2026, 1, 1⟩ = some ⟨2026, 7, 31⟩ ∧ e leven true .werknemer ⟨2025, 12, 31⟩ = none ∧ e leven false .werknemer ⟨2026, 1, 1⟩ = none ∧
    ({ ingang := Datum.nr ⟨2021, 1, 1⟩ } : Arbeidscontract).langerDanVijfJaar true = false ∧ ((acht.eindeVolgens684 false .werknemer (Datum.nr ⟨2026, 1, 1⟩) (some { soort := .elkeDag })).map Kalender.datumVan) = some ⟨2026, 7, 1⟩ := by decide +kernel

/-- **Art. 7:684 is de uitzondering op art. 7:667 lid 3.** Zonder afspraak op papier kan niemand een contract van acht jaar tussentijds opzeggen; na vijf jaar kan de werknemer dat toch, en dan betaalt hij geen vergoeding. Vertrekt hij eerder dan na zes maanden, of zegt de werkgever op, dan wel. -/
theorem art7_684_en_7_667_lid3 : let d : Arbeidscontract := { ingang := Datum.nr ⟨2021, 1, 1⟩, duur := .totEnMet (Datum.nr ⟨2028, 12, 31⟩) }; let juli := Datum.nr ⟨2026, 7, 31⟩
    let z (p : Arbeidspartij) (tegen : Dag) : Staandevoetzaak := { voorbeeldStaandeVoet p d false with handeling := { geval := { op := Datum.nr ⟨2026, 1, 15⟩, door := p, duur := { einde := { dienst := d } } }, tegen := tegen } }; let b (p : Arbeidspartij) (tegen : Dag) := ((z p tegen).vergoedingLid4Met684 false none).any (0 < ·)
    d.opzegbaarTegen juli = false ∧ (z .werknemer juli).inStrijd = true ∧ b .werknemer juli = false ∧ b .werknemer (juli - 1) = true ∧ b .werkgever juli = true ∧ (z .werkgever juli).vergoedingLid4Met684 false none = (z .werkgever juli).vergoedingLid4 none := by decide +kernel

/-- **Een werknemer kan zich niet voor langer dan vijf jaar vastleggen.** Een beding dat hem dit recht ontneemt, kan hij vernietigen; een kortere termijn mag wel. -/
theorem art7_684_lid2 (b : Afspraakbron) : art7_684_lid2_dwang.beding b true = .vernietigbaar ∧ art7_684_lid2_dwang.beding b false = .geldig := by cases b <;> decide

end Wetgeving.BurgerlijkWetboek
