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

/-- **De vorderingen van de kinderen zijn samen nooit meer dan het saldo van de nalatenschap.** Dat gaat over de hoofdsom; de verhoging van lid 4 kan er later bij komen. -/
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

/-- Art. 4:13 lid 5, tweede zin, 4:30 lid 2, slot, en 4:81 lid 6, tweede zin: art. 358 lid 1 van de Faillissementswet, de schone lei, geldt niet voor de vordering van een kind uit de verdeling, ook niet als er een vruchtgebruik op rust, en niet voor die van een legitimaris op de echtgenoot.
Is wat na de schuldsanering onbetaald bleef, nog af te dwingen? `vorderingVanKind`: het is een van deze vorderingen. -/
@[artikel "4:13" 5, artikel "4:30" 2, artikel "4:81" 6]
def art4_13_lid5_blijftAfdwingbaar (vorderingVanKind : Bool) : Bool := vorderingVanKind

/-- **De schone lei wist de creditcardschuld van moeder, niet wat zij haar kinderen uit vaders erfenis schuldig is**; bij haar overlijden kunnen zij de rest opeisen. -/
theorem art4_13_lid5_schoneLei (s e d : Dag) : art4_13_lid5_blijftAfdwingbaar true = true ∧ art4_13_lid5_blijftAfdwingbaar false = false ∧
    ({ schuldsanering := some s, saneringBeeindigd := some e, overleden := some d } : Langstlevende).vorderingOpeisbaar d = true := by simp [art4_13_lid5_blijftAfdwingbaar, Langstlevende.vorderingOpeisbaar]

/-- Wat de erflater, of de echtgenoot en het kind samen, anders over de verhoging bepaalden (art. 4:13 lid 4). -/
@[artikel "4:13" 4]
inductive Verhogingsafspraak where
  /-- Een ander jaarpercentage, in honderdsten, enkelvoudig over de hoofdsom. -/
  | percentage (honderdsten : Nat)
  /-- Een andere berekening, zoals rente op rente; hier staat de uitkomst. -/
  | uitkomst (verhoging : Nat)
  deriving DecidableEq, Repr

/-- Art. 4:13 lid 4: de verhoging na een aantal hele jaren en losse dagen: enkelvoudig, en alleen het deel van de wettelijke rente boven zes procent, tenzij anders is bepaald. -/
@[artikel "4:13" 4]
def art4_13_verhoging (voet : Dag → Nat) (afspraak : Option Verhogingsafspraak) (hoofdsom : Nat) (opengevallen : Dag) (jaren : Nat) (dagen : Nat := 0) : Nat := match afspraak with
  | none => enkelvoudigeRenteMetDagen (bovenZesProcent voet) hoofdsom opengevallen jaren dagen
  | some (.percentage p) => enkelvoudigeRenteMetDagen (fun _ => p) hoofdsom opengevallen jaren dagen
  | some (.uitkomst v) => v

/-- **Zolang de wettelijke rente niet boven zes procent komt, groeit de vordering van de kinderen niet**, hoe lang moeder ook leeft. De inflatie eet haar op. -/
theorem art4_13_geenGroei (voet : Dag → Nat) (h : ∀ d, voet d ≤ 600) (hoofdsom : Nat) (d : Dag) (n dagen : Nat) : art4_13_verhoging voet none hoofdsom d n dagen = 0 :=
  enkelvoudigeRenteMetDagen_nul _ _ _ _ _ fun x => Nat.sub_eq_zero_of_le (h x)

/-- **Bij een wettelijke rente van 8 procent komt er per jaar 2 procent bij, geen 8**, en geen rente op rente: na twee jaar is dat op € 100.000 precies € 4.000. Overlijdt moeder een half jaar later (181 dagen), dan komt er nog € 991 bij. Vier procent volgens het testament
geeft het dubbele. -/
theorem art4_13_achtProcent : art4_13_verhoging (fun _ => 800) none 100000 (Datum.nr ⟨2023, 1, 1⟩) 2 = 4000 ∧ art4_13_verhoging (fun _ => 800) none 100000 (Datum.nr ⟨2021, 1, 1⟩) 2 181 = 4991 ∧
    art4_13_verhoging (fun _ => 800) (some (.percentage 400)) 100000 (Datum.nr ⟨2023, 1, 1⟩) 2 = 8000 ∧ art4_13_verhoging (fun _ => 800) (some (.uitkomst 8160)) 100000 (Datum.nr ⟨2023, 1, 1⟩) 2 = 8160 := by decide +kernel

/-! ## De schulden (art. 4:14) -/

/-- Wie de echtgenoot op zijn plicht om de schulden te betalen kan aanspreken (art. 4:14 lid 1, eerste zin). -/
@[artikel "4:14" 1]
inductive Nakomingseiser where
  | schuldeiser
  /-- Een kind dat in de verdeling van art. 4:13 deelt; het kan eisen dat zij de schuldeiser betaalt. -/
  | kind
  | ander
  deriving DecidableEq, Repr

/-- Art. 4:14 lid 1, eerste zin: is de echtgenoot tegenover deze persoon verplicht de schulden van de nalatenschap te voldoen? -/
@[artikel "4:14" 1]
def Nakomingseiser.kanBetalingEisen (n : Nakomingseiser) (verdeeldNaar13 : Bool) : Bool := verdeeldNaar13 && n != .ander

/-- **Ook een kind kan eisen dat moeder vaders schulden betaalt**, niet alleen de schuldeiser zelf. -/
theorem art4_14_eisers (n : Nakomingseiser) : Nakomingseiser.kind.kanBetalingEisen true = true ∧ Nakomingseiser.schuldeiser.kanBetalingEisen true = true ∧ Nakomingseiser.ander.kanBetalingEisen true = false ∧
    n.kanBetalingEisen false = false := by cases n <;> decide

/-- Art. 4:14 lid 1 en 4: wie draagt onderling de schulden, ook als zij hoger zijn dan de baten? Eerst het bedrag voor de echtgenoot, dan dat voor de kinderen samen. Of zij een tekort uit eigen vermogen moet betalen, hangt af van art. 4:184 lid 2
(`art4_14_lid4_uitEigenVermogen`). -/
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

/-- Waarop een schuldeiser van de nalatenschap zich bij een kind wil verhalen (art. 4:14 lid 3). -/
@[artikel "4:14" 3]
inductive Verhaalsobjectkind where
  /-- De geldvordering op de echtgenoot van art. 4:13 lid 3. -/
  | geldvordering (waarde : Nat)
  /-- Al het andere van het kind. -/
  | eigenGoederen
  deriving DecidableEq, Repr

/-- Art. 4:14 lid 3: tot welk bedrag hij dit kan uitwinnen. De geldvordering is uitgezonderd van de bescherming; het aanwijzen van goederen van de echtgenoot helpt daar niet. -/
@[artikel "4:14" 3]
def Verhaalsobjectkind.uitwinbaar (v : Verhaalsobjectkind) (schuld alOntvangen : Nat) (echtgenootBiedtVerhaal : Bool) : Nat := match v with
  | .geldvordering w => min schuld w
  | .eigenGoederen => art4_14_uitwinbaarBijKind schuld alOntvangen echtgenootBiedtVerhaal

/-- **Een kind dat nog niets kreeg, kan voor vaders schulden niets kwijtraken**, behalve de vordering zelf; daarna nooit meer dan het kreeg. -/
theorem art4_14_kindVeilig (s o w : Nat) (b : Bool) : Verhaalsobjectkind.eigenGoederen.uitwinbaar s 0 b = 0 ∧ Verhaalsobjectkind.eigenGoederen.uitwinbaar s o b ≤ o ∧ Verhaalsobjectkind.eigenGoederen.uitwinbaar s o true = 0 ∧
    (Verhaalsobjectkind.geldvordering w).uitwinbaar s 0 b = min s w := by
  cases b <;> simp [Verhaalsobjectkind.uitwinbaar, art4_14_uitwinbaarBijKind, Nat.min_le_right]

/-! ## Vaststellen en herzien (art. 4:15) -/

/-- Art. 4:15 lid 1: wie stelt de vordering vast? Alleen voor zover de erfgenamen het niet eens worden, op verzoek de kantonrechter. -/
@[artikel "4:15" 1]
def art4_15_kantonrechter (overeenstemming verzoek : Bool) : Bool := !overeenstemming && verzoek

vereist WetboekVanBurgerlijkeRechtsvordering art "677" voor art4_15_kantonrechter omdat "art. 677 tot en met 679 gelden bij de vaststelling van overeenkomstige toepassing"

/-- Wie bij de wettelijke verdeling betrokken is (art. 4:15 en 4:16). -/
@[artikel "4:15" 2, artikel "4:16" 1, artikel "4:16" 4]
inductive Verdelingsbetrokkene where
  | echtgenoot
  | kind
  | ander
  deriving DecidableEq, Repr

/-- Wat er mis is met een vastgestelde vordering (art. 4:15 lid 2). -/
@[artikel "4:15" 2]
structure Vaststellingsfout where
  /-- a: dwaling over de waarde, met de maatstaf en het bewijsvermoeden van art. 3:196. -/
  toedeling : Toedeling
  /-- b: het saldo is op een andere manier verkeerd berekend. -/
  saldoOnjuist : Bool := false
  /-- c: niet berekend naar het deel van het kind. -/
  deelOnjuist : Bool := false
  /-- Een andere dwaling, in de zin van art. 6:228. -/
  gewoneDwaling : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:15 lid 2 met art. 3:200: de laatste dag om wijziging te vragen, drie jaar na de vaststelling. -/
@[artikel "4:15" 2]
def art4_15_laatsteDag (vaststelling : Dag) : Dag := vernietigingVerdelingLaatsteDag vaststelling

/-- Art. 4:15 lid 2: wijzigt de kantonrechter de vaststelling? Alleen op verzoek van een kind of de echtgenoot, en binnen drie jaar. De gewone dwaling is net als bij een verdeling geen grond (art. 3:199). -/
@[artikel "4:15" 2]
def Vaststellingsfout.wijzigen (f : Vaststellingsfout) (verzoeker : Verdelingsbetrokkene) (vaststelling op : Dag) : Bool :=
  (f.toedeling.vernietigbaar || f.saldoOnjuist || f.deelOnjuist || (f.gewoneDwaling && art3_199_gewoneDwalingGeldt true)) &&
    verzoeker != .ander && decide (op ≤ art4_15_laatsteDag vaststelling)

/-- **Wie door een verkeerde taxatie een vijfde te weinig kreeg, krijgt geen nieuwe berekening; wie door een rekenfout een euro te weinig kreeg wel.** Alleen bij dwaling over de waarde geldt de drempel van een vierde, gerekend over zijn eigen deel. -/
theorem art4_15_rekenfout (b : Verdelingsbetrokkene) : ({ toedeling := { toekomend := 100000, gekregen := 80000 } } : Vaststellingsfout).wijzigen b 0 0 = false ∧
    ({ toedeling := { toekomend := 100000, gekregen := 74999 } } : Vaststellingsfout).wijzigen .kind 0 0 = true ∧
    ({ toedeling := { toekomend := 100000, gekregen := 99999 }, saldoOnjuist := true } : Vaststellingsfout).wijzigen .echtgenoot 0 0 = true ∧
    ({ toedeling := { toekomend := 100000, gekregen := 99999 }, deelOnjuist := true } : Vaststellingsfout).wijzigen .kind 0 0 = true ∧
    ({ toedeling := { toekomend := 100000, gekregen := 99999 }, gewoneDwaling := true } : Vaststellingsfout).wijzigen b 0 0 = false := by cases b <;> decide +kernel

/-- **Na drie jaar staat de vordering vast, welke fout er ook in zit**; een schuldeiser kan er nooit om vragen. -/
theorem art4_15_drieJaar (f : Vaststellingsfout) (b : Verdelingsbetrokkene) (v op : Dag) (h : art4_15_laatsteDag v < op) : f.wijzigen b v op = false ∧ f.wijzigen .ander v v = false ∧
    art4_15_laatsteDag (Datum.nr ⟨2024, 5, 1⟩) = Datum.nr ⟨2027, 5, 1⟩ ∧ art4_15_kantonrechter true true = false :=
  ⟨by simp [Vaststellingsfout.wijzigen, Nat.not_le.2 h], by simp [Vaststellingsfout.wijzigen], by decide +kernel, rfl⟩

/-- Art. 4:15 lid 4 met art. 3:187: wie de papieren van de nalatenschap bewaart. -/
@[artikel "4:15" 4]
def art4_15_papieren (p : Boedelpapier) (meerderheid rechter : Option String) : Option String := p.bewaarder meerderheid rechter

/-- De papieren van het huis gaan mee met het huis, dus naar de echtgenoot die alles kreeg; over de rest beslist de meerderheid van de erfgenamen, of anders de rechter. -/
theorem art4_15_papieren_huis (m r : Option String) (n : String) : art4_15_papieren (.vanEenGoed "echtgenoot") m r = some "echtgenoot" ∧ art4_15_papieren .gemeenschappelijk (some n) r = some n ∧ art4_15_papieren .gemeenschappelijk none r = r := ⟨rfl, rfl, rfl⟩

/-- Art. 4:15 lid 4 met art. 3:188: alle erfgenamen dragen samen de schade van een tegenvaller die uit de tijd voor de vaststelling komt. -/
@[artikel "4:15" 4]
def art4_15_tegenvaller (t : Tegenvaller) (andersOvereengekomen : Bool) (op : Dag) : Bool := t.samenDragen andersOvereengekomen op

/-- Een andere afspraak gaat voor, zoals bij een gewone verdeling. -/
theorem art4_15_tegenvaller_afspraak (t : Tegenvaller) (op : Dag) : art4_15_tegenvaller t true op = false := by simp [art4_15_tegenvaller, Tegenvaller.samenDragen]

/-! ## Boedelbeschrijving en inlichtingen (art. 4:16) -/

/-- Art. 4:16 lid 1 en 3: wie kan een boedelbeschrijving met waardering verlangen, en is daarbij partij? -/
@[artikel "4:16" 1, artikel "4:16" 3]
def Verdelingsbetrokkene.kanBeschrijvingVerlangen : Verdelingsbetrokkene → Bool
  | .echtgenoot | .kind => true
  | .ander => false

/-- Wat de een van de ander kan vragen (art. 4:16 lid 4). -/
@[artikel "4:16" 4]
inductive Informatievraag where
  /-- Inzage in en afschrift van een stuk of bestand; `nodigVoorAanspraak`: nodig om zijn aanspraak vast te stellen. -/
  | stuk (nodigVoorAanspraak : Bool)
  /-- Een inlichting; zij wordt "desverzocht" gegeven. -/
  | inlichting (nodigVoorAanspraak : Bool)
  /-- Meewerken zodat een derde, zoals een bank, inlichtingen geeft. -/
  | medewerkingAanDerde
  deriving DecidableEq, Repr

/-- Art. 4:16 lid 4: moet `gevraagde` hieraan voldoen tegenover `vrager`? De echtgenoot en ieder kind hebben deze plichten alleen jegens elkaar; ook kinderen onderling. -/
@[artikel "4:16" 4]
def Informatievraag.verplicht (i : Informatievraag) (vrager gevraagde : Verdelingsbetrokkene) : Bool :=
  vrager != .ander && gevraagde != .ander && match i with
    | .stuk nodig | .inlichting nodig => nodig
    | .medewerkingAanDerde => true

/-- **Een kind mag vaders bankafschriften zien, maar niet moeders dagboek**, en moeder moet de bank toestaan om inlichtingen te geven. Wie buiten de verdeling staat, hoeft niets en kan niets vragen. -/
theorem art4_16_afschriften (i : Informatievraag) (b : Verdelingsbetrokkene) : (Informatievraag.stuk true).verplicht .kind .echtgenoot = true ∧ (Informatievraag.stuk false).verplicht .kind .echtgenoot = false ∧
    Informatievraag.medewerkingAanDerde.verplicht .kind .echtgenoot = true ∧ (Informatievraag.inlichting true).verplicht .kind .kind = true ∧ i.verplicht .ander b = false ∧ i.verplicht b .ander = false := by
  cases b <;> simp [Informatievraag.verplicht]

/-- De verplichte inlevering van een boedelbeschrijving (art. 4:16 lid 2). -/
@[artikel "4:16" 2]
structure Inleverplicht where
  uiterlijk : Dag
  /-- De rechtbank van deze woonplaats, van de echtgenoot of het kind zelf. -/
  griffieBijWoonplaats : String
  deriving DecidableEq, Repr

/-- Art. 4:16 lid 2: wanneer en waar de wettelijke vertegenwoordiger de beschrijving inlevert. `none`: de betrokkene heeft het vrije beheer over zijn vermogen of hoort niet bij de verdeling, dus geen plicht. -/
@[artikel "4:16" 2]
def art4_16_inleveren (betrokkene : Verdelingsbetrokkene) (vrijBeheer : Bool) (woonplaats : String) (overleden : Dag) : Option Inleverplicht :=
  if vrijBeheer || betrokkene == .ander then none else some ⟨jarenLater overleden 1, woonplaats⟩

/-- De vorm van de beschrijving (art. 4:16 lid 2). -/
@[artikel "4:16" 2]
inductive Beschrijvingsvorm where
  /-- Lid 1: de wet stelt hier geen eis. -/
  | vormvrij
  /-- Ondertekend door de wettelijk vertegenwoordiger "ter bevestiging van haar deugdelijkheid". -/
  | ondertekend
  | notarieleAkte
  deriving DecidableEq, Repr

/-- Art. 4:16 lid 2: welke vorm nodig is. `inleverplicht`: iemand zonder vrij beheer moet haar laten inleveren; alleen dan kan de kantonrechter een notariële akte eisen. -/
@[artikel "4:16" 2]
def art4_16_vorm (inleverplicht kantonrechterEistNotaris : Bool) : Beschrijvingsvorm := if !inleverplicht then .vormvrij else if kantonrechterEistNotaris then .notarieleAkte else .ondertekend

vereist WetboekVanBurgerlijkeRechtsvordering art "673" voor Verdelingsbetrokkene.kanBeschrijvingVerlangen omdat "op de beschrijving en waardering zijn art. 673 tot en met 676 van overeenkomstige toepassing"

/-- **Een meerderjarig kind moet er zelf om vragen; is het kind minderjarig, dan moet de beschrijving binnen een jaar bij de rechtbank van zijn woonplaats liggen, met de handtekening van zijn vertegenwoordiger.** Een vriend kan niets verlangen. -/
theorem art4_16_minderjarig (n : Bool) : Verdelingsbetrokkene.kind.kanBeschrijvingVerlangen = true ∧ Verdelingsbetrokkene.ander.kanBeschrijvingVerlangen = false ∧
    art4_16_inleveren .kind true "Delft" (Datum.nr ⟨2026, 3, 1⟩) = none ∧ art4_16_inleveren .kind false "Delft" (Datum.nr ⟨2026, 3, 1⟩) = some ⟨Datum.nr ⟨2027, 3, 1⟩, "Delft"⟩ ∧
    art4_16_vorm true false = .ondertekend ∧ art4_16_vorm true true = .notarieleAkte ∧ art4_16_vorm false n = .vormvrij :=
  ⟨rfl, rfl, rfl, by decide +kernel, rfl, rfl, rfl⟩

/-! ## Eerder betalen (art. 4:17) -/

/-- Art. 4:17 lid 1: wat na een betaling overblijft aan hoofdsom en verhoging. Zij gaat eerst van de hoofdsom af, tenzij de erflater, of de echtgenoot en het kind samen, bepaalden dat de verhoging voorgaat (`verhogingEerst`). -/
@[artikel "4:17" 1]
def art4_17_rest (hoofdsom verhoging betaling : Nat) (verhogingEerst : Bool := false) : Nat × Nat :=
  if verhogingEerst then (hoofdsom - (betaling - verhoging), verhoging - betaling) else (hoofdsom - betaling, verhoging - (betaling - hoofdsom))

/-- **Hier gaat de betaling eerst van de hoofdsom af, bij gewone schulden eerst van de rente** (art. 6:44). Dat is gunstig voor de langstlevende: alleen de hoofdsom groeit. Bepaalt het testament dat de verhoging voorgaat, dan rekent men als bij een gewone schuld. -/
theorem art4_17_andersDan6_44 : art4_17_rest 100 20 100 = (0, 20) ∧ (art6_44_rest 100 0 20 100).2 = (0, 20) ∧ art4_17_rest 100 20 60 = (40, 20) ∧ (art6_44_rest 60 0 20 100).2 = (0, 60) ∧
    art4_17_rest 100 20 60 true = (60, 0) := by decide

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

/-- Art. 4:17: mag de echtgenoot, of zijn erfgenaam, nu betalen? De kantonrechter beslist over de goedkeuring naar de maatstaf van art. 4:26 lid 1 (`art4_17_lid3_belangen`). -/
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

/-- **Tijdens een faillissement beslist de curator of de weduwe van de verdeling afziet, bij surseance zijzelf, maar niet zonder de bewindvoerder.** Ook bij curatele of bewind kan het nog, volgens de regels die daarvoor gelden. -/
theorem art4_18_failliet : StaatEchtgenoot.failliet.verklaarder = "curator" ∧ StaatEchtgenoot.schuldsanering.verklaarder = "bewindvoerder" ∧
    StaatEchtgenoot.surseance.verklaarder = "echtgenoot met medewerking van de bewindvoerder" ∧ StaatEchtgenoot.onderCuratele.verklaarder = "volgens de regels van de curatele" ∧
    StaatEchtgenoot.goederenOnderBewind.verklaarder = "volgens de regels van het bewind" := by decide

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

/-- Art. 4:18 lid 1: is de verdeling ongedaan gemaakt? Ook de inschrijving moet binnen de termijn, en vóór het openvallen valt er niets ongedaan te maken. -/
@[artikel "4:18" 1]
def Ongedaanmaking.geldig (o : Ongedaanmaking) : Bool :=
  o.notarieel && o.volmachtVoldoet && decide (erfrechtBegin o.overleden o.beschikkingGewijsde ≤ o.verklaring) && decide (o.verklaring ≤ o.ingeschreven) && o.uiterlijk.any (o.ingeschreven ≤ ·)

/-- **Op tijd naar de notaris is niet genoeg: ook de inschrijving moet binnen drie maanden.** Bij een vermiste telt de dag van de beschikking. -/
theorem art4_18_inschrijving : let o : Ongedaanmaking := { overleden := Datum.nr ⟨2026, 2, 3⟩, verklaring := Datum.nr ⟨2026, 5, 1⟩, ingeschreven := Datum.nr ⟨2026, 5, 4⟩ }
    o.uiterlijk = some (Datum.nr ⟨2026, 5, 4⟩) ∧ o.geldig = true ∧ { o with ingeschreven := Datum.nr ⟨2026, 5, 6⟩ }.geldig = false ∧
    { o with ingeschreven := Datum.nr ⟨2026, 5, 6⟩, beschikkingGewijsde := some (Datum.nr ⟨2026, 4, 1⟩) }.geldig = true := by decide +kernel

/-- Art. 4:18 lid 2, eerste zin: vanaf wanneer de verdeling geacht wordt er niet te zijn geweest: terug tot het openvallen. `none`: er is geen geldige verklaring. -/
@[artikel "4:18" 2]
def Ongedaanmaking.werktVanaf (o : Ongedaanmaking) : Option Dag := if o.geldig then some o.overleden else none

/-- Art. 4:18 lid 2, tweede zin: blijft een recht staan dat een ander, ook een mede-erfgenaam, van de echtgenoot kreeg? Ja als hij het "voor het verstrijken" van de termijn kreeg, de laatste dag inbegrepen; en zonder geldige verklaring is er niets teruggedraaid. -/
@[artikel "4:18" 2]
def Ongedaanmaking.derdeHoudtRecht (o : Ongedaanmaking) (verkregen : Dag) : Bool := o.werktVanaf.isNone || o.uiterlijk.any (verkregen ≤ ·)

/-- **Wie voor de ongedaanmaking de auto van de weduwe kocht, houdt hem**, hoewel de verklaring terugwerkt tot de sterfdag. Ook op de laatste dag van de termijn, hier 4 mei, kan dat nog. -/
theorem art4_18_auto (v : Dag) : let o : Ongedaanmaking := { overleden := Datum.nr ⟨2026, 2, 3⟩, verklaring := Datum.nr ⟨2026, 4, 1⟩, ingeschreven := Datum.nr ⟨2026, 4, 1⟩ }
    o.werktVanaf = some (Datum.nr ⟨2026, 2, 3⟩) ∧ o.derdeHoudtRecht (Datum.nr ⟨2026, 3, 1⟩) = true ∧ o.derdeHoudtRecht (Datum.nr ⟨2026, 5, 4⟩) = true ∧ o.derdeHoudtRecht (Datum.nr ⟨2026, 5, 5⟩) = false ∧
    { o with notarieel := false }.derdeHoudtRecht v = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by simp [Ongedaanmaking.derdeHoudtRecht, Ongedaanmaking.werktVanaf, Ongedaanmaking.geldig]⟩

/-- Art. 4:18 lid 2, derde zin: betalingen van schulden die de echtgenoot vóór de verklaring deed, worden verrekend. Wat ieder daarvan draagt, de echtgenoot eerst; leeskeuze: naar erfdeel, want na de ongedaanmaking zijn zij gewone deelgenoten (art. 3:172).
`betalingen`: de dag en het bedrag. `none`: zonder geldige verklaring valt er niets te verrekenen en draagt de echtgenoot alles (art. 4:14 lid 1). -/
@[artikel "4:18" 2]
def Ongedaanmaking.verrekening (o : Ongedaanmaking) (betalingen : List (Dag × Nat)) (erfdelen : List Nat) : Option (List Nat) :=
  o.werktVanaf.map fun _ => evenredig ((betalingen.filter fun b => decide (b.1 ≤ o.verklaring)).map (·.2)).sum erfdelen

/-- **Betaalde de weduwe eerst de uitvaart van € 9.000, dan dragen de kinderen na de ongedaanmaking alsnog hun deel.** Wat zij na de verklaring betaalt, valt er niet onder. -/
theorem art4_18_uitvaart : let o : Ongedaanmaking := { overleden := Datum.nr ⟨2026, 2, 3⟩, verklaring := Datum.nr ⟨2026, 4, 1⟩, ingeschreven := Datum.nr ⟨2026, 4, 2⟩ }
    o.verrekening [(Datum.nr ⟨2026, 2, 10⟩, 9000), (Datum.nr ⟨2026, 4, 2⟩, 500)] [1, 1, 1] = some [3000, 3000, 3000] ∧ { o with notarieel := false }.verrekening [(Datum.nr ⟨2026, 2, 10⟩, 9000)] [1, 1, 1] = none := by decide +kernel

/-- Tekenen en inschrijven mag op dezelfde dag, maar niet in de omgekeerde volgorde. -/
theorem art4_18_zelfdeDag : let o : Ongedaanmaking := { overleden := Datum.nr ⟨2026, 2, 3⟩, verklaring := Datum.nr ⟨2026, 4, 1⟩, ingeschreven := Datum.nr ⟨2026, 4, 1⟩ }
    o.geldig = true ∧ { o with ingeschreven := Datum.nr ⟨2026, 3, 31⟩ }.geldig = false ∧ { o with verklaring := Datum.nr ⟨2026, 2, 2⟩ }.geldig = false ∧ { o with verklaring := Datum.nr ⟨2026, 2, 3⟩ }.geldig = true ∧ { o with volmachtVoldoet := false }.geldig = false ∧ { o with notarieel := false }.geldig = false := by decide +kernel

/-- Een meerderjarig kind met een termijn hoeft niet langs de kantonrechter; voor een minderjarig kind volstaat diens goedkeuring. -/
theorem art4_17_eenVanBeide (g v : Bool) : ({ heeftWilsrecht := true, termijnGesteld := true, goedkeuringKantonrechter := g } : VroegeBetaling).mag = true ∧
    ({ heeftWilsrecht := true, termijnGesteld := true, vrijBeheer := false, goedkeuringKantonrechter := true } : VroegeBetaling).mag = true ∧ ({ heeftWilsrecht := true, vrijBeheer := v, goedkeuringKantonrechter := g } : VroegeBetaling).mag = false := by
  cases g <;> cases v <;> decide

/-- **Zit moeder in de schuldsanering, dan kan het kind zijn geld opeisen zolang die loopt**; daarna niet meer. -/
theorem art4_13_sanering : ({ schuldsanering := some 10 } : Langstlevende).vorderingOpeisbaar 20 = true ∧ ({ schuldsanering := some 10, saneringBeeindigd := some 30 } : Langstlevende).vorderingOpeisbaar 29 = true ∧ ({ schuldsanering := some 10, saneringBeeindigd := some 30 } : Langstlevende).vorderingOpeisbaar 30 = false := by decide

/-- Ook wat moeder op de dag van haar verklaring nog betaalde, wordt verrekend; leeskeuze, omdat de regel alleen dagen kent en niet weet wat er die dag eerst kwam. -/
theorem art4_18_verrekenenOpDeDag : let d := Datum.nr ⟨2026, 4, 1⟩
    ({ overleden := Datum.nr ⟨2026, 1, 12⟩, verklaring := d, ingeschreven := d } : Ongedaanmaking).verrekening [(d, 900)] [1, 1, 1] = some [300, 300, 300] := by decide +kernel

end Wetgeving.BurgerlijkWetboek
