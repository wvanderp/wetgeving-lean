import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verdeling
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Algemeen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Nakoming

/-!
# Burgerlijk Wetboek Boek 4, titel 3, afdeling 1: de wettelijke verdeling (art. 4:13–4:18)

Bron: BWBR0002761, toestand 1 juli 2025.
<https://wetten.overheid.nl/BWBR0002761/2025-07-01>

De langstlevende krijgt alle goederen en alle schulden, de kinderen een geldvordering die meestal pas bij haar overlijden opeisbaar is. De
rechten van de kinderen op de goederen zelf (art. 4:19–4:27) staan in `Wilsrechten.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater maandenLater)

/-! ## De verdeling (art. 4:13 lid 1–3) -/

/-- Art. 4:13 lid 1 en 6: geldt de wettelijke verdeling? `afdelingUitgesloten`: het testament laat de afdeling geheel buiten toepassing. -/
@[artikel "4:13" 1, artikel "4:13" 6]
def art4_13_vanToepassing (echtgenootErft : Bool) (relatie : Relatie) (ervendeKinderen : Nat) (afdelingUitgesloten : Bool) : Bool :=
  echtgenootErft && relatie.echtgenootInTitel3 && decide (1 ≤ ervendeKinderen) && !afdelingUitgesloten

/-- **Zonder kinderen is er niets te verdelen, na scheiding van tafel en bed evenmin**; onterft de erflater zijn vrouw, dan geldt de wettelijke verdeling ook niet. -/
theorem art4_13_grenzen (r : Relatie) (n : Nat) (u : Bool) : art4_13_vanToepassing true r 0 u = false ∧ art4_13_vanToepassing true .tafelEnBedGescheiden n u = false ∧
    art4_13_vanToepassing false r n u = false ∧ art4_13_vanToepassing true .geregistreerd 1 false = true := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · cases r <;> cases u <;> rfl
  · simp [art4_13_vanToepassing, Relatie.echtgenootInTitel3]
  · simp [art4_13_vanToepassing]

/-- De uitkomst van de wettelijke verdeling. -/
@[artikel "4:13" 2, artikel "4:13" 3]
structure WettelijkeVerdeling where
  /-- Lid 2: de goederen gaan van rechtswege naar de echtgenoot. -/
  goederenEchtgenoot : Nat
  /-- Lid 2: ook de schulden komen voor zijn rekening, met de uitgaven voor testamentaire lasten van de gezamenlijke erfgenamen. -/
  schuldenEchtgenoot : Nat
  /-- Lid 3: de geldvordering van elk kind. -/
  vorderingen : List Nat
  deriving DecidableEq, Repr

/-- Art. 4:13 lid 2 en 3: de verdeling. `erfdelen`: de gewichten van de kinderen naast dat van de echtgenoot; bij versterf allemaal 1 (art. 4:11 lid 1). -/
@[artikel "4:13" 2, artikel "4:13" 3]
def art4_13_verdeling (goederen schulden lasten : Nat) (echtgenoot : Nat) (kinderen : List Nat) : WettelijkeVerdeling :=
  { goederenEchtgenoot := goederen
    schuldenEchtgenoot := schulden + lasten
    vorderingen := (evenredig (goederen - (schulden + lasten)) (echtgenoot :: kinderen)).tail }

/-- **Een vrouw en twee kinderen erven € 300.000**: zij krijgt alles op haar naam, de kinderen ieder een vordering van € 100.000. -/
theorem art4_13_gezin : art4_13_verdeling 340000 40000 0 1 [1, 1] = { goederenEchtgenoot := 340000, schuldenEchtgenoot := 40000, vorderingen := [100000, 100000] } := by decide

/-- **De kinderen kunnen de langstlevende nooit armer maken dan de nalatenschap zelf**: hun vorderingen zijn samen hoogstens het saldo. -/
theorem art4_13_hoogstensSaldo (g s l e : Nat) (ks : List Nat) : (art4_13_verdeling g s l e ks).vorderingen.sum ≤ g - (s + l) := by
  have h := evenredig_nietMeer (g - (s + l)) (e :: ks)
  simp only [art4_13_verdeling, evenredig, List.map_cons, List.sum_cons, List.tail_cons] at *
  exact Nat.le_trans (Nat.le_add_left _ _) h

/-- **Bij een negatief saldo erven de kinderen een vordering van nul, geen schuld.** De echtgenoot houdt de schulden (art. 4:14 lid 4). -/
theorem art4_13_negatief (g s l e : Nat) (ks : List Nat) (h : g ≤ s + l) : (art4_13_verdeling g s l e ks).vorderingen.sum = 0 := by
  have := art4_13_hoogstensSaldo g s l e ks; omega

/-! ## Wanneer opeisbaar, en de verhoging (art. 4:13 lid 3–5) -/

/-- Wat er met de langstlevende is gebeurd, met de dagen (art. 4:13 lid 3 en 5). -/
@[artikel "4:13" 3, artikel "4:13" 5, artikel "4:81" 2, artikel "4:81" 6]
structure Langstlevende where
  overleden : Option Dag := none
  failliet : Option Dag := none
  /-- De schuldsaneringsregeling natuurlijke personen is van toepassing verklaard. -/
  schuldsanering : Option Dag := none
  /-- Zij is beëindigd op grond van art. 356 lid 2 van de Faillissementswet. -/
  saneringBeeindigd : Option Dag := none
  /-- Een geval dat de erflater in zijn testament noemt, bijvoorbeeld hertrouwen. -/
  gevalUitTestament : Option Dag := none
  deriving DecidableEq, Repr

/-- Loopt de schuldsanering op dag `op`? -/
@[artikel "4:13" 5, artikel "4:81" 6]
def Langstlevende.inSanering (l : Langstlevende) (op : Dag) : Bool := l.schuldsanering.any (· ≤ op) && !l.saneringBeeindigd.any (· ≤ op)

/-- Art. 4:13 lid 3 en 5: is de vordering van het kind op dag `op` opeisbaar? Een voldaan deel telt niet meer; voor de rest eindigt de opeisbaarheid met de schuldsanering. -/
@[artikel "4:13" 3, artikel "4:13" 5]
def Langstlevende.vorderingOpeisbaar (l : Langstlevende) (op : Dag) : Bool :=
  l.overleden.any (· ≤ op) || l.failliet.any (· ≤ op) || l.inSanering op || l.gevalUitTestament.any (· ≤ op)

vereist Faillissementswet art "356" lid 2 voor Langstlevende.inSanering omdat "de beëindiging van de schuldsanering maakt de vordering weer niet opeisbaar"
vereist Faillissementswet art "358" lid 1 voor Langstlevende.inSanering omdat "de schone lei geldt niet voor de vordering van het kind"

/-- **Hertrouwt moeder, dan kunnen de kinderen nog steeds niets opeisen**, tenzij vader dat in zijn testament schreef. -/
theorem art4_13_hertrouwen (d : Dag) : ({} : Langstlevende).vorderingOpeisbaar d = false ∧ ({ gevalUitTestament := some d } : Langstlevende).vorderingOpeisbaar d = true := by
  simp [Langstlevende.vorderingOpeisbaar, Langstlevende.inSanering]

/-- **De schuldsanering opent een venster dat weer dichtgaat.** Na het einde kan het kind de rest pas bij het overlijden opeisen; de schone lei neemt de vordering niet weg. -/
theorem art4_13_lid5_venster (s e op : Dag) (h : e ≤ op) : ({ schuldsanering := some s, saneringBeeindigd := some e } : Langstlevende).vorderingOpeisbaar op = false ∧
    (s < e → ({ schuldsanering := some s, saneringBeeindigd := some e } : Langstlevende).vorderingOpeisbaar s = true) ∧
    ({ schuldsanering := some s, saneringBeeindigd := some e, overleden := some op } : Langstlevende).vorderingOpeisbaar op = true := by
  refine ⟨by simp [Langstlevende.vorderingOpeisbaar, Langstlevende.inSanering, h], fun hs => ?_, by simp [Langstlevende.vorderingOpeisbaar]⟩
  simp [Langstlevende.vorderingOpeisbaar, Langstlevende.inSanering, Nat.not_le.2 hs]

/-- Art. 4:13 lid 4: de verhoging na een aantal hele jaren: enkelvoudig, en alleen het deel van de wettelijke rente boven zes procent. `afspraak`: een ander jaarpercentage (in honderdsten) van de erflater, of van echtgenoot en kind samen. -/
@[artikel "4:13" 4]
def art4_13_verhoging (voet : Dag → Nat) (afspraak : Option Nat) (hoofdsom : Nat) (opengevallen : Dag) (jaren : Nat) : Nat :=
  enkelvoudigeRente (afspraak.elim (bovenZesProcent voet) fun a _ => a) hoofdsom opengevallen jaren

/-- **Zolang de wettelijke rente niet boven zes procent komt, groeit de vordering van de kinderen niet**, hoe lang moeder ook leeft. De inflatie eet haar op. -/
theorem art4_13_geenGroei (voet : Dag → Nat) (h : ∀ d, voet d ≤ 600) (hoofdsom : Nat) (d : Dag) (n : Nat) : art4_13_verhoging voet none hoofdsom d n = 0 :=
  enkelvoudigeRente_nul _ _ _ _ fun x => Nat.sub_eq_zero_of_le (h x)

/-- **Bij een wettelijke rente van 8 procent komt er per jaar 2 procent bij, geen 8**, en geen rente op rente: na twee jaar is dat op € 100.000 precies € 4.000. -/
theorem art4_13_achtProcent : art4_13_verhoging (fun _ => 800) none 100000 (Datum.nr ⟨2023, 1, 1⟩) 2 = 4000 := by decide +kernel

/-! ## De schulden (art. 4:14) -/

/-- Art. 4:14 lid 1 en 4: wie draagt onderling de schulden, ook als zij hoger zijn dan de baten? Eerst het bedrag voor de echtgenoot, dan dat voor de kinderen samen. -/
@[artikel "4:14" 1, artikel "4:14" 4]
def art4_14_draagplicht (schulden : Nat) : Nat × Nat := (schulden, 0)

/-- Bij de wettelijke verdeling is de uitkomst dezelfde als `art4_13_verdeling` zegt: alles voor de echtgenoot. -/
theorem art4_14_alsVerdeling (g s l e : Nat) (ks : List Nat) : (art4_14_draagplicht (s + l)).1 = (art4_13_verdeling g s l e ks).schuldenEchtgenoot ∧ (art4_14_draagplicht (s + l)).2 = 0 := ⟨rfl, rfl⟩

/-- Art. 4:14 lid 2: de opbrengst van de verkregen goederen: eerst de schulden van de nalatenschap en die van de gemeenschap, dan pas de eigen schulden van de echtgenoot. -/
@[artikel "4:14" 2]
def art4_14_verhaal (opbrengst : Nat) (nalatenschapEnGemeenschap eigenSchulden : List Nat) : List (List Nat) := verdeelOpbrengst opbrengst [nalatenschapEnGemeenschap, eigenSchulden]

/-- **De schuldeisers van de overledene hoeven niet te delen met die van de weduwe.** Pas als zij alles hebben, zijn haar eigen schuldeisers aan de beurt. -/
theorem art4_14_voorrang (n : Nat) (a b : List Nat) (h : n ≤ a.sum) : ((art4_14_verhaal n a b).tail.map List.sum).sum = 0 := art3_277_leeg n a [b] h

/-- Art. 4:14 lid 3: tot welk bedrag een schuldeiser van de nalatenschap de eigen goederen van een kind kan uitwinnen. `alOntvangen`: waarmee de vordering door betaling of overdracht van goederen is verminderd; `echtgenootBiedtVerhaal`: het kind wijst goederen van de echtgenoot aan die volstaan. -/
@[artikel "4:14" 3]
def art4_14_uitwinbaarBijKind (schuld alOntvangen : Nat) (echtgenootBiedtVerhaal : Bool) : Nat := if echtgenootBiedtVerhaal then 0 else min schuld alOntvangen

/-- **Een kind dat nog niets kreeg, kan voor vaders schulden niets kwijtraken**, behalve de vordering zelf; daarna nooit meer dan het kreeg. -/
theorem art4_14_kindVeilig (s o : Nat) (b : Bool) : art4_14_uitwinbaarBijKind s 0 b = 0 ∧ art4_14_uitwinbaarBijKind s o b ≤ o ∧ art4_14_uitwinbaarBijKind s o true = 0 := by
  cases b <;> simp [art4_14_uitwinbaarBijKind, Nat.min_le_right]

/-! ## Vaststellen en herzien (art. 4:15) -/

/-- Art. 4:15 lid 1: wie stelt de vordering vast? Alleen voor zover de erfgenamen het niet eens worden, op verzoek de kantonrechter. -/
@[artikel "4:15" 1]
def art4_15_kantonrechter (overeenstemming verzoek : Bool) : Bool := !overeenstemming && verzoek

vereist WetboekVanBurgerlijkeRechtsvordering art "677" voor art4_15_kantonrechter omdat "art. 677 tot en met 679 gelden bij de vaststelling van overeenkomstige toepassing"

/-- Wat er mis is met een vastgestelde vordering (art. 4:15 lid 2). -/
@[artikel "4:15" 2]
structure Vaststellingsfout where
  /-- a: dwaling over de waarde, met de maatstaf en het bewijsvermoeden van art. 3:196. -/
  toedeling : Toedeling
  /-- b: het saldo is op een andere manier verkeerd berekend. -/
  saldoOnjuist : Bool := false
  /-- c: niet berekend naar het deel van het kind. -/
  deelOnjuist : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:15 lid 2: wijzigt de kantonrechter de vaststelling? -/
@[artikel "4:15" 2]
def Vaststellingsfout.wijzigen (f : Vaststellingsfout) : Bool := f.toedeling.vernietigbaar || f.saldoOnjuist || f.deelOnjuist

/-- Art. 4:15 lid 2 met art. 3:200: de laatste dag om wijziging te vragen, drie jaar na de vaststelling. -/
@[artikel "4:15" 2]
def art4_15_laatsteDag (vaststelling : Dag) : Dag := vernietigingVerdelingLaatsteDag vaststelling

/-- **Een huis dat een vijfde te laag is getaxeerd, geeft geen nieuwe berekening; een rekenfout van een euro wel.** Alleen bij dwaling over de waarde geldt de drempel van een vierde. -/
theorem art4_15_rekenfout : ({ toedeling := { toekomend := 100000, gekregen := 80000 } } : Vaststellingsfout).wijzigen = false ∧
    ({ toedeling := { toekomend := 100000, gekregen := 74999 } } : Vaststellingsfout).wijzigen = true ∧
    ({ toedeling := { toekomend := 100000, gekregen := 99999 }, saldoOnjuist := true } : Vaststellingsfout).wijzigen = true := by decide

/-- De drie jaar lopen ook door als het kind niets van de fout weet. -/
theorem art4_15_drieJaar : art4_15_laatsteDag (Datum.nr ⟨2024, 5, 1⟩) = Datum.nr ⟨2027, 5, 1⟩ ∧ art4_15_kantonrechter true true = false := by decide +kernel

/-- Art. 4:15 lid 4: ook op de vaststelling past art. 3:188: alle erfgenamen dragen samen de schade van een tegenvaller die uit de tijd voor de verdeling komt. Art. 3:187 regelt waar de papieren blijven. -/
@[artikel "4:15" 4]
def art4_15_tegenvaller (t : Tegenvaller) (andersOvereengekomen : Bool) (op : Dag) : Bool := t.samenDragen andersOvereengekomen op

/-- Een andere afspraak gaat voor, zoals bij een gewone verdeling. -/
theorem art4_15_tegenvaller_afspraak (t : Tegenvaller) (op : Dag) : art4_15_tegenvaller t true op = false := by simp [art4_15_tegenvaller, Tegenvaller.samenDragen]

/-! ## Boedelbeschrijving en inlichtingen (art. 4:16) -/

/-- Wie bij de wettelijke verdeling betrokken is (art. 4:16). -/
@[artikel "4:16" 1, artikel "4:16" 4]
inductive Verdelingsbetrokkene where
  | echtgenoot
  | kind
  | ander
  deriving DecidableEq, Repr

/-- Art. 4:16 lid 1 en 4: wie kan een boedelbeschrijving met waardering, inzage, afschrift en inlichtingen verlangen? -/
@[artikel "4:16" 1, artikel "4:16" 4]
def Verdelingsbetrokkene.kanBeschrijvingEnInzageVerlangen : Verdelingsbetrokkene → Bool
  | .echtgenoot | .kind => true
  | .ander => false

/-- Art. 4:16 lid 2: de laatste dag waarop de wettelijke vertegenwoordiger de beschrijving bij de griffie inlevert. `none`: de betrokkene heeft het vrije beheer over zijn vermogen, dus geen plicht. -/
@[artikel "4:16" 2]
def art4_16_inleverenTot (vrijBeheer : Bool) (overleden : Dag) : Option Dag := if vrijBeheer then none else some (jarenLater overleden 1)

/-- De vorm van de beschrijving (art. 4:16 lid 2 en 3). -/
@[artikel "4:16" 2, artikel "4:16" 3]
def art4_16_vorm (kantonrechterEistNotaris : Bool) : Verdelingsvorm := if kantonrechterEistNotaris then .notarieelMetGoedkeuring else .vormvrij

vereist WetboekVanBurgerlijkeRechtsvordering art "673" voor Verdelingsbetrokkene.kanBeschrijvingEnInzageVerlangen omdat "op de beschrijving en waardering zijn art. 673 tot en met 676 van overeenkomstige toepassing"

/-- **Een meerderjarig kind moet er zelf om vragen; is het kind minderjarig, dan moet de beschrijving er binnen een jaar liggen.** Een vriend kan niets verlangen, en onderhands volstaat tenzij de rechter anders bepaalt. -/
theorem art4_16_minderjarig : Verdelingsbetrokkene.kind.kanBeschrijvingEnInzageVerlangen = true ∧ Verdelingsbetrokkene.ander.kanBeschrijvingEnInzageVerlangen = false ∧
    art4_16_inleverenTot true (Datum.nr ⟨2026, 3, 1⟩) = none ∧ art4_16_inleverenTot false (Datum.nr ⟨2026, 3, 1⟩) = some (Datum.nr ⟨2027, 3, 1⟩) ∧ art4_16_vorm false = .vormvrij := by decide +kernel

/-! ## Eerder betalen (art. 4:17) -/

/-- Art. 4:17 lid 1: wat na een betaling overblijft aan hoofdsom en verhoging. Zonder andere afspraak gaat zij eerst van de hoofdsom af. -/
@[artikel "4:17" 1]
def art4_17_rest (hoofdsom verhoging betaling : Nat) : Nat × Nat := (hoofdsom - betaling, verhoging - (betaling - hoofdsom))

/-- **Hier gaat de betaling eerst van de hoofdsom af, bij gewone schulden eerst van de rente** (art. 6:44). Dat is gunstig voor de langstlevende: alleen de hoofdsom groeit. -/
theorem art4_17_andersDan6_44 : art4_17_rest 100 20 100 = (0, 20) ∧ (art6_44_rest 100 0 20 100).2 = (0, 20) ∧ art4_17_rest 100 20 60 = (40, 20) ∧ (art6_44_rest 60 0 20 100).2 = (0, 60) := by decide

/-- Wat er bij een vroege betaling speelt (art. 4:17 lid 2 en 3). -/
@[artikel "4:17" 2, artikel "4:17" 3]
structure VroegeBetaling where
  /-- Het kind kan een verzoek doen als bedoeld in art. 4:19–4:22. -/
  heeftWilsrecht : Bool
  /-- Er is gehandeld naar art. 4:25 lid 3: het kind kreeg een redelijke termijn en de andere kinderen bericht. -/
  termijnGesteld : Bool := false
  /-- Het kind is meerderjarig en heeft het vrije beheer over zijn vermogen. -/
  vrijBeheer : Bool := true
  goedkeuringKantonrechter : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:17: mag de echtgenoot nu betalen? -/
@[artikel "4:17" 1, artikel "4:17" 2, artikel "4:17" 3]
def VroegeBetaling.mag (v : VroegeBetaling) : Bool := !v.heeftWilsrecht || (v.termijnGesteld && (v.vrijBeheer || v.goedkeuringKantonrechter))

/-- **Een stiefouder kan het recht van een kind op de spullen niet stilletjes afkopen.** Voor een minderjarig kind is ook de kantonrechter nodig. -/
theorem art4_17_afkopen : ({ heeftWilsrecht := true } : VroegeBetaling).mag = false ∧ ({ heeftWilsrecht := false } : VroegeBetaling).mag = true ∧
    ({ heeftWilsrecht := true, termijnGesteld := true, vrijBeheer := false } : VroegeBetaling).mag = false := by decide

/-! ## Ongedaan maken (art. 4:18) -/

/-- Wie de bevoegdheid uitoefent (art. 4:18 lid 3). -/
@[artikel "4:18" 3]
inductive StaatEchtgenoot where
  | gewoon
  | onderCuratele
  | goederenOnderBewind
  | failliet
  | schuldsanering
  | surseance
  deriving DecidableEq, Repr

/-- Art. 4:18 lid 3: wie legt de verklaring af? -/
@[artikel "4:18" 3]
def StaatEchtgenoot.verklaarder : StaatEchtgenoot → String
  | .gewoon => "echtgenoot"
  | .onderCuratele => "volgens de regels van de curatele"
  | .goederenOnderBewind => "volgens de regels van het bewind"
  | .failliet => "curator"
  | .schuldsanering => "bewindvoerder"
  | .surseance => "echtgenoot met medewerking van de bewindvoerder"

/-- **Tijdens een faillissement beslist de curator of de weduwe van de verdeling afziet, bij surseance zijzelf.** Curatele neemt haar die keuze niet af. -/
theorem art4_18_failliet : StaatEchtgenoot.failliet.verklaarder = "curator" ∧ StaatEchtgenoot.schuldsanering.verklaarder = "bewindvoerder" ∧
    StaatEchtgenoot.surseance.verklaarder ≠ StaatEchtgenoot.schuldsanering.verklaarder := by decide

/-- De verklaring van art. 4:18 lid 1. -/
@[artikel "4:18" 1, artikel "4:18" 4]
structure Ongedaanmaking where
  overleden : Dag
  /-- Lid 4: bij een vermiste de dag waarop de beschikking in kracht van gewijsde ging. -/
  beschikkingGewijsde : Option Dag := none
  notarieel : Bool := true
  verklaring : Dag
  ingeschreven : Dag
  /-- Bij een gemachtigde: een uitdrukkelijke schriftelijke volmacht voor dit doel. -/
  volmachtVoldoet : Bool := true
  deriving DecidableEq, Repr

/-- Art. 4:18 lid 1 en 4: de laatste dag. Op de drie maanden past de Algemene termijnenwet, want het is niet meer dan drie maanden (art. 4 van die wet). -/
@[artikel "4:18" 1, artikel "4:18" 4]
def Ongedaanmaking.uiterlijk (o : Ongedaanmaking) : Option Dag := AlgemeneTermijnenwet.einddag (erfrechtBegin o.overleden o.beschikkingGewijsde) (.maanden 3)

/-- Art. 4:18 lid 1: is de verdeling ongedaan gemaakt? Ook de inschrijving moet binnen de termijn. -/
@[artikel "4:18" 1]
def Ongedaanmaking.geldig (o : Ongedaanmaking) : Bool :=
  o.notarieel && o.volmachtVoldoet && decide (o.verklaring ≤ o.ingeschreven) && o.uiterlijk.any (o.ingeschreven ≤ ·)

/-- **Op tijd naar de notaris is niet genoeg: ook de inschrijving moet binnen drie maanden.** Bij een vermiste telt de dag van de beschikking. -/
theorem art4_18_inschrijving : let o : Ongedaanmaking := { overleden := Datum.nr ⟨2026, 2, 3⟩, verklaring := Datum.nr ⟨2026, 5, 1⟩, ingeschreven := Datum.nr ⟨2026, 5, 4⟩ }
    o.uiterlijk = some (Datum.nr ⟨2026, 5, 4⟩) ∧ o.geldig = true ∧ { o with ingeschreven := Datum.nr ⟨2026, 5, 6⟩ }.geldig = false ∧
    { o with ingeschreven := Datum.nr ⟨2026, 5, 6⟩, beschikkingGewijsde := some (Datum.nr ⟨2026, 4, 1⟩) }.geldig = true := by decide +kernel

/-- Art. 4:18 lid 2: blijft een recht staan dat een ander, ook een mede-erfgenaam, vóór het einde van de termijn kreeg? De verklaring werkt verder terug tot het openvallen. -/
@[artikel "4:18" 2]
def Ongedaanmaking.derdeHoudtRecht (o : Ongedaanmaking) (verkregen : Dag) : Bool := o.uiterlijk.any (verkregen < ·)

/-- **Wie voor de ongedaanmaking de auto van de weduwe kocht, houdt hem**, hoewel de verklaring terugwerkt. -/
theorem art4_18_auto : let o : Ongedaanmaking := { overleden := Datum.nr ⟨2026, 2, 3⟩, verklaring := Datum.nr ⟨2026, 4, 1⟩, ingeschreven := Datum.nr ⟨2026, 4, 1⟩ }
    o.derdeHoudtRecht (Datum.nr ⟨2026, 3, 1⟩) = true ∧ o.derdeHoudtRecht (Datum.nr ⟨2026, 6, 1⟩) = false := by decide +kernel

/-- Tekenen en inschrijven mag op dezelfde dag, maar niet in de omgekeerde volgorde. -/
theorem art4_18_zelfdeDag : let o : Ongedaanmaking := { overleden := Datum.nr ⟨2026, 2, 3⟩, verklaring := Datum.nr ⟨2026, 4, 1⟩, ingeschreven := Datum.nr ⟨2026, 4, 1⟩ }
    o.geldig = true ∧ { o with ingeschreven := Datum.nr ⟨2026, 3, 31⟩ }.geldig = false ∧ { o with volmachtVoldoet := false }.geldig = false ∧ { o with notarieel := false }.geldig = false := by decide +kernel

/-- Een meerderjarig kind met een termijn hoeft niet langs de kantonrechter; voor een minderjarig kind volstaat diens goedkeuring. -/
theorem art4_17_eenVanBeide (g v : Bool) : ({ heeftWilsrecht := true, termijnGesteld := true, goedkeuringKantonrechter := g } : VroegeBetaling).mag = true ∧
    ({ heeftWilsrecht := true, termijnGesteld := true, vrijBeheer := false, goedkeuringKantonrechter := true } : VroegeBetaling).mag = true ∧ ({ heeftWilsrecht := true, vrijBeheer := v, goedkeuringKantonrechter := g } : VroegeBetaling).mag = false := by
  cases g <;> cases v <;> decide

end Wetgeving.BurgerlijkWetboek
