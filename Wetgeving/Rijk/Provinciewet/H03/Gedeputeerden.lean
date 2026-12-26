import Wetgeving.Rijk.Gemeentewet.H03.Wethouders
import Wetgeving.Rijk.Provinciewet.H02.Vergadering

/-!
# Provinciewet, hoofdstuk III: de gedeputeerden (art. 34–50)

Bron: BWBR0005645, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0005645/2026-07-01>

De onverenigbare betrekkingen (art. 35c), de eed (40a) en de verboden handelingen (40c) staan in `H02/Samenstelling.lean`. Art. 48 en 51 zijn vervallen.
-/

namespace Wetgeving.Provinciewet

/-! ## Art. 34 en 35: het college en de benoeming -/

/-- Art. 34 lid 1: de commissaris en de gedeputeerden vormen samen gedeputeerde staten. `P`: het type van de personen. -/
@[artikel "34" 1]
structure College (P : Type) where
  commissaris : P
  gedeputeerden : List P

/-- Art. 34 lid 1: de leden van gedeputeerde staten. -/
@[artikel "34" 1]
def College.leden {P : Type} (c : College P) : List P := c.commissaris :: c.gedeputeerden

/-- Art. 34 lid 2: de commissaris is voorzitter van gedeputeerde staten. -/
@[artikel "34" 2]
def College.voorzitter {P : Type} (c : College P) : P := c.commissaris

/-- De voorzitter is altijd lid van gedeputeerde staten; van provinciale staten is hij dat nooit. -/
theorem College.voorzitterIsLid {P : Type} (c : College P) : c.voorzitter ∈ c.leden ∧ c.leden.length = c.gedeputeerden.length + 1 ∧
    onverenigbaar .statenlid (.commissaris true) = true := ⟨List.mem_cons_self .., rfl, by decide⟩

/-- Art. 35 lid 1: provinciale staten benoemen de gedeputeerden, in een geheime stemming (art. 31). -/
@[artikel "35" 1]
def art35_lid1_geldig (door : Orgaan) (geheim : Bool) : Bool := door == .staten && (geheim || !art31_lid1_geheim true)

/-- Art. 35 lid 2: de commissaris hoort de uitkomst van de onderhandelingen en kan zijn opvattingen geven. Een veto is het niet. -/
@[artikel "35" 2]
def art35_lid2_voldaan (geinformeerd gelegenheidOpvattingen _commissarisMeeEens : Bool) : Bool := geinformeerd && gelegenheidOpvattingen

/-- Een openlijke stemming is niet genoeg, en alleen provinciale staten kunnen benoemen. -/
theorem art35_benoeming (o : Orgaan) (g i k m : Bool) : (art35_lid1_geldig o g = true ↔ o = .staten ∧ g = true) ∧ art35_lid2_voldaan i k m = (i && k) := by
  cases o <;> cases g <;> simp [art35_lid1_geldig, art31_lid1_geheim, art35_lid2_voldaan]

/-! ## Art. 35a: aantal en tijdbesteding -/

/-- Art. 35a lid 1 en 3: ten minste drie gedeputeerden, en ten hoogste zeven, of negen als er een of meer in deeltijd werken. Het inwonertal en het aantal
statenleden doen er niet toe. -/
@[artikel "35a" 1, artikel "35a" 3]
def art35a_aantalToegestaan (aantal : Nat) (deeltijd : Bool) : Bool := decide (3 ≤ aantal) && decide (aantal ≤ if deeltijd then 9 else 7)

/-- Alle aantallen die mogen. -/
theorem art35a_aantallen : (List.range 12).filter (art35a_aantalToegestaan · false) = [3, 4, 5, 6, 7] ∧
    (List.range 12).filter (art35a_aantalToegestaan · true) = [3, 4, 5, 6, 7, 8, 9] := by decide

/-- Art. 35a lid 4, naar de letter: de normen samen, in procenten van een volledige functie, zijn ten hoogste tien procent meer dan "indien alle gedeputeerden een
volledige functie zouden vervullen". -/
@[artikel "35a" 4]
def art35a_lid4_letterlijk (normen : List Nat) : Bool := decide (10 * normen.sum ≤ 11 * (100 * normen.length))

/-- Art. 35a lid 2–4: zijn deze normen toegestaan? Interpretatiekeuze: letterlijk begrenst lid 4 niets (`art35a_lid4_leeg`). Vergeleken wordt daarom met het
hoogste aantal zonder deeltijd, zeven, zoals art. 36 lid 3 Gemeentewet dat uitdrukkelijk doet. -/
@[artikel "35a" 2, artikel "35a" 3, artikel "35a" 4]
def art35a_normToegestaan (normen : List Nat) : Bool :=
  let deeltijd := normen.any (· != 100)
  art35a_aantalToegestaan normen.length deeltijd && normen.all (fun n => decide (n ≤ 100)) && (!deeltijd || decide (10 * normen.sum ≤ 11 * (100 * 7)))

/-- **De grens van tien procent in lid 4 houdt letterlijk niets tegen.** Hetzelfde aantal gedeputeerden in volledige functie is altijd meer tijd dan een deel ervan
in deeltijd, dus de grens is nooit te halen. -/
theorem art35a_lid4_leeg (normen : List Nat) (h : ∀ n ∈ normen, n ≤ 100) : art35a_lid4_letterlijk normen = true := by
  have : normen.sum ≤ 100 * normen.length := by
    induction normen with
    | nil => simp
    | cons n l ih =>
      have h1 := h n (List.mem_cons_self ..)
      have h2 := ih fun m hm => h m (List.mem_cons_of_mem _ hm)
      simp only [List.sum_cons, List.length_cons]; omega
  simp only [art35a_lid4_letterlijk, decide_eq_true_eq]; omega

/-- De rekensom zelf klopt met de tekst: tien procent boven volledig is de grens. Alleen kan niemand meer dan een volledige functie vervullen, dus er komt nooit iemand aan. -/
theorem art35a_lid4_grens : art35a_lid4_letterlijk [110, 110, 110] = true ∧ art35a_lid4_letterlijk [110, 110, 111] = false := by decide

/-- Zeven voltijds mag, acht niet; negen op 85 procent mag, negen op 86 niet; en niemand werkt meer dan een volledige functie. -/
theorem art35a_norm : art35a_normToegestaan (List.replicate 7 100) = true ∧ art35a_normToegestaan (List.replicate 8 100) = false ∧
    art35a_normToegestaan (List.replicate 9 85) = true ∧ art35a_normToegestaan (List.replicate 9 86) = false ∧ art35a_normToegestaan [100, 100, 110] = false ∧
    art35a_normToegestaan [100, 50] = false := by decide

/-! ## Art. 35b: vereisten -/

/-- Art. 35b lid 3: ontheffing van het ingezetenschap: een jaar, in bijzondere gevallen telkens met hoogstens een jaar verlengd. -/
@[artikel "35b" 3]
def art35b_lid3_ontheffingGeldt (o : Gemeentewet.Woonontheffing) (dag : Dag) : Bool :=
  o.jarenPerBesluit.all (· == 1) && (decide (o.jarenPerBesluit.length ≤ 1) || o.bijzonderGeval) && decide (o.vanaf ≤ dag) &&
    decide (dag < Kalender.jarenLater o.vanaf o.jarenPerBesluit.length)

/-- Art. 35b: de vereisten bij de benoeming: die van art. 10, een verklaring omtrent het gedrag van ten hoogste drie maanden oud, en geen gedeputeerde in een andere
provincie. Van het ingezetenschap kan ontheffing zijn verleend. -/
@[artikel "35b" 1, artikel "35b" 2, artikel "35b" 3, artikel "35b" 4]
def art35b_vereisten {G : Type} (p : Kieswet.Persoon G) (provincie : G → Bool) (benoeming : Datum)
    (vog : Option WetJustitieleEnStrafvorderlijkeGegevens.Verklaring) (ontheffing : Option Gemeentewet.Woonontheffing) (gedeputeerdeElders : Bool) : Bool :=
  p.nederlander && (p.woontIn provincie || ontheffing.any (art35b_lid3_ontheffingGeldt · benoeming.nr)) && Datum.leeftijdBereikt p.geboren benoeming 18 &&
    !p.ontzet benoeming && vog.any (WetJustitieleEnStrafvorderlijkeGegevens.vogOpgesteldBinnen 3 · benoeming.nr) && !gedeputeerdeElders

/-- **Zonder ontheffing is art. 35b precies art. 10 plus een verklaring omtrent het gedrag plus geen tweede provincie.** Wie gedeputeerde kan worden, kan dus ook statenlid
worden. -/
theorem art35b_naastArt10 {G : Type} (p : Kieswet.Persoon G) (w : G → Bool) (d : Datum) (v : Option WetJustitieleEnStrafvorderlijkeGegevens.Verklaring) (e : Bool) :
    art35b_vereisten p w d v none e = (art10_vereisten p w d && v.any (WetJustitieleEnStrafvorderlijkeGegevens.vogOpgesteldBinnen 3 · d.nr) && !e) := by
  simp [art35b_vereisten, art10_vereisten]

/-- Ontheffing helpt alleen tegen het wonen buiten de provincie. **Een niet-Nederlander kan nooit gedeputeerde worden**, ook niet met ontheffing. -/
theorem art35b_ontheffing {G : Type} (p : Kieswet.Persoon G) (w : G → Bool) (d : Datum) (v : Option WetJustitieleEnStrafvorderlijkeGegevens.Verklaring)
    (o : Gemeentewet.Woonontheffing) (e : Bool) (h : art35b_lid3_ontheffingGeldt o d.nr = true) :
    art35b_vereisten p w d v (some o) e = (p.nederlander && Datum.leeftijdBereikt p.geboren d 18 && !p.ontzet d &&
      v.any (WetJustitieleEnStrafvorderlijkeGegevens.vogOpgesteldBinnen 3 · d.nr) && !e) := by
  simp [art35b_vereisten, h]

/-! ## Art. 36–42: van verkiezing tot nieuw college -/

/-- Art. 36: na de verkiezing benoemen provinciale staten in nieuwe samenstelling de gedeputeerden. -/
@[artikel "36"]
def art36_magBenoemen (naVerkiezing nieuweSamenstelling : Bool) : Bool := !naVerkiezing || nieuweSamenstelling

/-- Art. 37 en 41: "ten minste de helft van het met inachtneming van artikel 35a bepaalde aantal gedeputeerden". -/
@[artikel "37", artikel "41" 1, artikel "41" 2]
def helftBereikt (bepaaldAantal aantal : Nat) : Bool := decide (bepaaldAantal ≤ 2 * aantal)

/-- Art. 37 en 41 lid 1: de dag waarop de helft de benoeming heeft aangenomen. Dan gaan de eerste benoemingen in en treden de oude gedeputeerden af. `aangenomen`:
op volgorde van dag. -/
@[artikel "37", artikel "41" 1]
def art41_lid1_wisseldag (bepaaldAantal : Nat) (aangenomen : List Dag) : Option Dag := aangenomen[(bepaaldAantal + 1) / 2 - 1]?

/-- Art. 37: de benoeming gaat in op de wisseldag, of als hij later aanneemt op die latere dag. -/
@[artikel "37"]
def art37_ingang (wisseldag aangenomen : Dag) : Dag := max wisseldag aangenomen

/-- Er is nooit een gat tussen het oude en het nieuwe college: op de wisseldag heeft minstens de helft aangenomen. -/
theorem art41_geenGat (n : Nat) (l : List Dag) (d : Dag) (h : art41_lid1_wisseldag n l = some d) : helftBereikt n ((n + 1) / 2) = true ∧ (n + 1) / 2 - 1 < l.length ∧
    d ≤ art37_ingang d 0 := by
  refine ⟨by simp only [helftBereikt, decide_eq_true_eq]; omega, (List.getElem?_eq_some_iff.mp h).1, Nat.le_max_left ..⟩

/-- Art. 38 en 40: een opengevallen plaats of een geweigerde benoeming leidt "zo spoedig mogelijk" tot een nieuwe benoeming, tenzij provinciale staten bij een
tussentijdse vacature het aantal verminderen. -/
@[artikel "38", artikel "40"]
def nieuweBenoemingNodig (tussentijdseVacature geweigerd statenVerminderenAantal : Bool) : Bool := geweigerd || (tussentijdseVacature && !statenVerminderenAantal)

/-- Art. 39: de laatste dag om de benoeming aan te nemen: de tiende dag na de kennisgeving. -/
@[artikel "39"]
def art39_uiterlijk (kennisgeving : Dag) : Option Dag := AlgemeneTermijnenwet.einddag kennisgeving (.dagen 10)

/-- Art. 39: is de benoeming aangenomen? Zwijgen geldt als weigeren. -/
@[artikel "39"]
def art39_aangenomen (kennisgeving : Dag) (antwoord : Option (Dag × Bool)) : Bool :=
  antwoord.any fun (dag, ja) => ja && (art39_uiterlijk kennisgeving).any (dag ≤ ·)

/-- Art. 41 lid 2: is minder dan de helft in functie, dan treedt de commissaris in de plaats van gedeputeerde staten. -/
@[artikel "41" 2]
def art41_lid2_commissarisVervangt (bepaaldAantal inFunctie : Nat) : Bool := !helftBereikt bepaaldAantal inFunctie

/-- Bij zeven gedeputeerden kunnen er drie opstappen; bij de vierde bestuurt de commissaris alleen. -/
theorem art41_zeven : art41_lid2_commissarisVervangt 7 4 = false ∧ art41_lid2_commissarisVervangt 7 3 = true ∧ art41_lid2_commissarisVervangt 6 3 = false ∧
    art41_lid1_wisseldag 7 [10, 11, 11, 15, 20] = some 15 ∧ art37_ingang 15 10 = 15 ∧ art37_ingang 15 20 = 20 := by decide

/-- Art. 42: de dag waarop het ontslag ingaat: een maand later, of eerder als de opvolger aanneemt; bij onmiddellijk ontslag meteen. -/
@[artikel "42" 1, artikel "42" 2]
def art42_ingang (ontslagGenomen : Dag) (onmiddellijk : Bool) (opvolgerNeemtAan : Option Dag) : Dag :=
  let maand := Kalender.maandenLater ontslagGenomen 1
  if onmiddellijk then ontslagGenomen else (opvolgerNeemtAan.map (min maand)).getD maand

/-! ## Art. 40b: nevenfuncties -/

/-- Art. 40b lid 1–4: de gedeputeerde houdt zich aan de regels: niet ongewenst, gemeld en openbaar. Wie voltijds werkt, maakt ook de inkomsten openbaar. -/
@[artikel "40b" 1, artikel "40b" 2, artikel "40b" 3, artikel "40b" 4]
def art40b_inOrde (n : Gemeentewet.Nevenfunctie) (deeltijd : Bool) : Bool := !n.ongewenst && n.gemeld && n.openbaar && (deeltijd || n.inkomstenOpenbaar)

/-- Art. 40b lid 4 en 66 lid 3: inkomsten zijn uiterlijk 1 april na het kalenderjaar openbaar. -/
@[artikel "40b" 4, artikel "66" 3]
def inkomstenUiterlijk (kalenderjaar : Nat) : Datum := ⟨kalenderjaar + 1, 4, 1⟩

/-- Art. 40b lid 5 en 66 lid 4: inkomsten zijn het fiscale loon zonder de eindheffingsbestanddelen. -/
@[artikel "40b" 5, artikel "66" 4]
def inkomstenUitNevenfunctie (loon eindheffing : Nat) : Nat := loon - eindheffing

vereist WetOpDeLoonbelasting1964 art "9" voor inkomstenUitNevenfunctie omdat "wat loon is"
vereist WetOpDeLoonbelasting1964 art "31" voor inkomstenUitNevenfunctie omdat "de eindheffingsbestanddelen"

/-! ## Art. 43–43j: bezoldiging -/

/-- Art. 43 lid 3–7 en 65 lid 3–6: de bestemming van een inkomst van een gedeputeerde of commissaris. Wat uit een ambtshalve nevenfunctie komt, gaat naar de provinciale kas;
andere inkomsten worden verrekend, behalve bij een gedeputeerde in deeltijd. -/
@[artikel "43" 1, artikel "43" 3, artikel "43" 4, artikel "43" 5, artikel "43" 6, artikel "43" 7, artikel "65" 1, artikel "65" 3, artikel "65" 4, artikel "65" 5, artikel "65" 6]
def bestemming (deeltijd : Bool) : Gemeentewet.Inkomst → Gemeentewet.Bestemming
  | .bezoldiging => .behouden
  | .krachtensWet => .behouden
  | .overigTenLasteVanGemeente => .nietToegestaan
  | .ambtshalveNevenfunctie => .gemeentekas
  | .andereNevenfunctie => if deeltijd then .behouden else .verrekend

vereist WetSchadeloosstellingLedenTweedeKamer art "3" voor bestemming omdat "hoe andere inkomsten worden verrekend"

/-- Art. 43 lid 1, 2 en 8 en 65 lid 1, 2 en 7: wat bij AMvB wordt geregeld. Alleen lid 2 is een mogelijkheid. -/
@[artikel "43" 1, artikel "43" 2, artikel "43" 8, artikel "65" 1, artikel "65" 2, artikel "65" 7]
def rechtspositieregels : List (String × Grondwet.Opdracht) :=
  [("bezoldiging", ⟨.bijOfKrachtens, true⟩), ("kosten en voorzieningen", ⟨.bijOfKrachtens, false⟩), ("opgave van neveninkomsten", ⟨.bijOfKrachtens, true⟩)]

/-- Art. 43a en 43i: waarop beslag mogelijk is, ook bij een vordering van de ontvanger; een kostenvergoeding telt niet mee. Art. 43j: een uitkering na het ambt of aan
nabestaanden geldt als bezoldiging. -/
@[artikel "43a" 1, artikel "43a" 2, artikel "43i", artikel "43j"]
def voorBeslag (b : Gemeentewet.Bezoldiging) : Nat := b.bedrag - b.beslagvrijeVoet

vereist WetboekVanBurgerlijkeRechtsvordering art "475c" voor voorBeslag omdat "de beslagvrije voet"
vereist Invorderingswet1990 art "19" voor voorBeslag omdat "invordering bij een derde geldt als beslag"

/-- Art. 43b en 43c: wat de provincie met de bezoldiging kan verrekenen: niet meer dan waarop beslag kan, maar voor huisvesting of voeding ook uit de beslagvrije voet. -/
@[artikel "43b", artikel "43c" 1, artikel "43c" 2, artikel "43c" 3]
def verrekenbaar (b : Gemeentewet.Bezoldiging) (schuld huisvestingOfVoeding : Nat) : Nat :=
  min schuld (voorBeslag b) + min huisvestingOfVoeding (min b.bedrag b.beslagvrijeVoet)

/-- De verschuldigde bezoldiging wordt nooit meer dan geheel verrekend. -/
theorem verrekenbaar_nietMeer (b : Gemeentewet.Bezoldiging) (s h : Nat) : verrekenbaar b s h ≤ b.bedrag := by simp only [verrekenbaar, voorBeslag]; omega

/-- Art. 43d: de korting voor een schuldeiser: bij erkenning, een onherroepelijke uitspraak of een authentieke akte, en niet naast beslag, faillissement, surseance of
schuldsanering. -/
@[artikel "43d" 1, artikel "43d" 2, artikel "43d" 3]
def korting (b : Gemeentewet.Bezoldiging) (k : Gemeentewet.Korting) (vordering : Nat) : Nat :=
  if !k.beslagOfInsolventie && (k.erkend || k.onherroepelijkeUitspraak || k.authentiekeAkte) then min vordering (voorBeslag b) else 0

/-- Art. 43e en 43f: bij beslag, verrekening en korting samen (art. 475b lid 2 Rv) krijgt schuldeiser `i` zijn deel naar evenredigheid, naar beneden afgerond. -/
@[artikel "43e", artikel "43f"]
def art43f_deel (beschikbaar : Nat) (schulden : List Nat) (i : Nat) : Nat := beschikbaar * schulden.getD i 0 / schulden.sum

vereist WetboekVanBurgerlijkeRechtsvordering art "475b" lid 2 voor art43f_deel omdat "samenloop van beslagen"

/-- Art. 43g lid 1: overdracht of verpanding geldt alleen voor het deel waarop beslag kan. -/
@[artikel "43g" 1]
def overdraagbaar (b : Gemeentewet.Bezoldiging) (overgedragen : Nat) : Nat := min overgedragen (voorBeslag b)

/-- Art. 43g lid 2 en 43h: bevrijdt betaling aan een gemachtigde de provincie? Bij een schriftelijke volmacht, en na het einde daarvan alleen als de opdracht niet meer op tijd kon
worden ingetrokken. -/
@[artikel "43g" 2, artikel "43h"]
def betalingAanGemachtigdeBevrijdt (schriftelijk geeindigd nogTijdigInTeTrekken : Bool) : Bool := schriftelijk && !(geeindigd && nogTijdigInTeTrekken)

/-! ## Art. 44–44b: verlof en vervanging -/

/-- Art. 44 lid 1–3 en 5: gedeputeerde staten moeten het verlof verlenen: bij zwangerschap zes tot vier weken voor de vermoedelijke bevalling, bij ziekte van meer dan acht weken, ten
hoogste drie keer per zittingsperiode. De commissaris kan het namens een zieke vragen als vervanging dringend nodig is. -/
@[artikel "44" 1, artikel "44" 2, artikel "44" 3, artikel "44" 5]
def art44_toewijzen (v : Gemeentewet.Verlofverzoek) (verklaringBijgevoegd : Bool) (alVerleendDezeZittingsperiode : Nat) : Bool :=
  decide (alVerleendDezeZittingsperiode < 3) && verklaringBijgevoegd && match v with
    | .zwangerschap ingang bevalling => decide (ingang + weken 4 ≤ bevalling) && decide (bevalling ≤ ingang + weken 6)
    | .ziekte lang doorCommissaris nietInStaat dringend => lang && (!doorCommissaris || (nietInStaat && dringend))

/-- Art. 44 lid 4 en 44b lid 2: verlof en vervanging eindigen als zestien weken zijn verstreken sinds de ingang. -/
@[artikel "44" 4, artikel "44b" 2]
def art44_lid4_einde (ingang : Dag) : Dag := ingang + weken 16

/-- Art. 44a lid 1: gedeputeerde staten beslissen uiterlijk op de veertiende dag na indiening. -/
@[artikel "44a" 1]
def art44a_uiterlijk (indiening : Dag) : Option Dag := AlgemeneTermijnenwet.einddag indiening (.dagen 14)

/-- Art. 44a lid 2: de beslissing volgt de verklaring van de arts of verloskundige en noemt de dag van ingang. -/
@[artikel "44a" 2]
def art44a_lid2_inOrde (volgtVerklaring noemtIngangsdag : Bool) : Bool := volgtVerklaring && noemtIngangsdag

/-- Art. 44b lid 1 en 3: de vervanger telt niet mee voor het hoogste aantal gedeputeerden (art. 35a lid 1 en lid 3, tweede volzin); valt hij uit, dan kan er voor de rest van het verlof een
nieuwe komen. -/
@[artikel "44b" 1, artikel "44b" 3]
def art44b_aantalToegestaan (gedeputeerden vervangers metVerlof : Nat) (deeltijd : Bool) : Bool :=
  art35a_aantalToegestaan gedeputeerden deeltijd && decide (vervangers ≤ metVerlof)

/-- Zeven gedeputeerden met één vervanger mag dus, acht gewone gedeputeerden niet, en een vervanger zonder verlof ook niet. -/
theorem art44b_vervanger : art44b_aantalToegestaan 7 1 1 false = true ∧ art44b_aantalToegestaan 8 0 0 false = false ∧ art44b_aantalToegestaan 7 1 0 false = false := by decide

/-! ## Art. 45–50: ontslag, en optreden voor gedeputeerde staten -/

/-- Art. 45 lid 2, 46 lid 2 en 49: moeten provinciale staten ontslaan, of mogen zij het? -/
@[artikel "45" 1, artikel "45" 2, artikel "46" 1, artikel "46" 2, artikel "49"]
def statenMoetenOntslaan : Gemeentewet.Ontslaggrond → Bool
  | .houdtOnverenigbareFunctie | .verliestVereiste | .aanvaardtOnverenigbareFunctie => true
  | .vertrouwenOpgezegd => false

/-- Art. 45 lid 3 en 46 lid 2: het ontslag gaat direct na de bekendmaking in. Art. 49 zegt dat niet. -/
@[artikel "45" 3, artikel "46" 2]
def terstondNaBekendmaking : Gemeentewet.Ontslaggrond → Bool
  | .vertrouwenOpgezegd => false
  | .houdtOnverenigbareFunctie | .verliestVereiste | .aanvaardtOnverenigbareFunctie => true

/-- Art. 45 lid 4, 46 lid 2 en 49: moeten provinciale staten de gedeputeerde vooraf horen? Nooit: art. 4:8 Awb "is niet van toepassing". -/
@[artikel "45" 4, artikel "46" 2, artikel "49"]
def moetHoren (_ : Gemeentewet.Ontslaggrond) (b : Awb.Art4_8_Belanghebbende) : Bool := (fun artikel4_8Geldt => artikel4_8Geldt && Awb.art4_8_horen b) false

/-- Art. 50: wat de rechter bij een ontslag beoordeelt: niet de gronden. -/
@[artikel "50"]
def art50_rechterToetst : Gemeentewet.Ontslagbezwaar → Bool
  | .gronden => false
  | .totstandkoming => true

/-- **Een gedeputeerde kan zonder gesprek worden ontslagen, en de rechter kijkt niet naar de reden.** Zonder deze regel had de Awb hem een zienswijze gegeven. -/
theorem ontslag_zonderGesprek : ∃ b : Awb.Art4_8_Belanghebbende, Awb.art4_8_horen b = true ∧ (∀ g, moetHoren g b = false) ∧ art50_rechterToetst .gronden = false ∧ art50_rechterToetst .totstandkoming = true :=
  ⟨{ bedenkingenVerwacht := true, steuntOpZijnGegevens := true, nietZelfVerstrekt := true }, by decide, fun _ => rfl, rfl, rfl⟩

/-- Art. 47: mag een gedeputeerde als gemachtigde of adviseur optreden? Niet "in zaken die aan de uitspraak van gedeputeerde staten zijn onderworpen", zoals een administratief beroep. De
Gemeentewet heeft deze bepaling niet. -/
@[artikel "47"]
def art47_magOptreden (gemachtigdeOfAdviseur aanUitspraakGSOnderworpen : Bool) : Bool := !(gemachtigdeOfAdviseur && aanUitspraakGSOnderworpen)

/-- Het verbod gaat verder dan art. 15: daar is optreden voor een derde alleen verboden als de provincie zelf partij is. -/
theorem art47_ruimerDanArt15 (u : Bool) : art47_magOptreden true u = !u ∧ art47_magOptreden false u = true ∧ art15_verboden (.gemachtigdeInGeschil false) false = false := by cases u <;> decide

end Wetgeving.Provinciewet
