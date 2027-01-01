import Basis.Verwijzing

/-!
# Burgerlijk Wetboek Boek 6, art. 6:107 en 6:108: schade van naasten bij letsel en overlijden

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

De bedragen voor affectieschade staan in een algemene maatregel van bestuur, die nog niet is uitgewerkt; zij zijn hier invoer. Bedragen in centen.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- De band met het slachtoffer (art. 6:107 lid 2 en 6:108 lid 4). Bij a tot en met f gaat het in beide artikelen om de band "ten tijde van de gebeurtenis"; bij g zegt alleen art. 6:108 dat. -/
@[artikel "6:107" 2, artikel "6:108" 4]
inductive Naastenband where
  /-- a: echtgenoot of geregistreerde partner. -/
  | echtgenoot (gescheidenTafelEnBed : Bool)
  /-- b: levensgezel. -/
  | levensgezel (duurzaamGemeenschappelijkeHuishouding : Bool)
  /-- c -/ | ouder
  /-- d -/ | kind
  /-- e: hij zorgde voor het slachtoffer. -/
  | zorgdeVoor (duurzaamInGezinsverband : Bool)
  /-- f: het slachtoffer zorgde voor hem. -/
  | werdVerzorgdDoor (duurzaamInGezinsverband : Bool)
  /-- g: een ander. `zoNauw`: de band is zo nauw dat redelijkheid en billijkheid eisen dat hij als naaste geldt (open norm). `bijGebeurtenis`: zo nauw was hij al ten tijde van de gebeurtenis. -/
  | ander (zoNauw bijGebeurtenis : Bool)
  deriving DecidableEq, Repr

/-- Art. 6:107 lid 2: hij is een naaste van de gekwetste. Onder g eist de tekst niet dat de band er al was ten tijde van de gebeurtenis. -/
@[artikel "6:107" 2]
def Naastenband.isNaaste : Naastenband → Bool
  | .echtgenoot g => !g
  | .levensgezel d | .zorgdeVoor d | .werdVerzorgdDoor d => d
  | .ouder | .kind => true
  | .ander n _ => n

/-- Art. 6:108 lid 4: hij is een naaste van de overledene. De lijst is die van art. 6:107 lid 2, op onder g na: daar moet de band "ten tijde van de gebeurtenis" zo nauw zijn. -/
@[artikel "6:108" 4]
def Naastenband.isNaasteBijOverlijden : Naastenband → Bool
  | .ander n t => n && t
  | b => b.isNaaste

/-- **Wie pas na het ongeval een zeer nauwe band kreeg, kan bij letsel een naaste zijn, maar bij overlijden niet.** Voor de echtgenoot, de levensgezel, ouders, kinderen en wie zorgde of werd verzorgd zijn de twee lijsten gelijk. -/
theorem naaste_bandNaGebeurtenis : (Naastenband.ander true false).isNaaste = true ∧ (Naastenband.ander true false).isNaasteBijOverlijden = false ∧ (Naastenband.ander true true).isNaasteBijOverlijden = true ∧
    (Naastenband.ander false true).isNaasteBijOverlijden = false ∧ ∀ b : Naastenband, (∀ n t, b ≠ .ander n t) → b.isNaasteBijOverlijden = b.isNaaste := by
  refine ⟨rfl, rfl, rfl, rfl, fun b h => ?_⟩
  cases b with
  | ander n t => exact absurd rfl (h n t)
  | _ => rfl

/-- **Een broer of zus staat niet in de lijst.** Hij moet een bijzonder nauwe band aantonen, een ouder of kind niet. -/
theorem naaste_broer (n t : Bool) : (Naastenband.ander n t).isNaaste = n ∧ Naastenband.ouder.isNaaste = true ∧ Naastenband.kind.isNaaste = true := ⟨rfl, rfl, rfl⟩

/-! ## Letsel (art. 6:107) -/

/-- Wat een ander dan het slachtoffer bij letsel kan vragen. -/
@[artikel "6:107" 1]
inductive Letselpost where
  /-- a: kosten die een derde voor het slachtoffer maakte. `uitVerzekering`: hij deed dat op grond van een verzekering; `zelfVorderbaar`: het slachtoffer had ze zelf
  kunnen vorderen. -/
  | kostenDerde (uitVerzekering zelfVorderbaar : Bool)
  /-- b: affectieschade. -/
  | affectieschade (band : Naastenband) (ernstigEnBlijvendLetsel : Bool)
  deriving DecidableEq, Repr

/-- Art. 6:107 lid 1: komt deze post voor vergoeding in aanmerking? Hoeveel er na een verweer (lid 5) overblijft, zegt `Letselpost.bedrag`. -/
@[artikel "6:107" 1]
def Letselpost.vergoed (aansprakelijk : Bool) : Letselpost → Bool
  | .kostenDerde v z => aansprakelijk && !v && z
  | .affectieschade b e => aansprakelijk && b.isNaaste && e

/-- Art. 6:107 lid 5: wat de aansprakelijke voor deze post betaalt. Hij "kan hetzelfde verweer voeren dat hem jegens de gekwetste ten dienste zou hebben gestaan": `verweer` zegt wat er na dat verweer van een bedrag overblijft, zoals de helft bij half eigen schuld
(art. 6:101). `gevraagd`: de kosten van de derde of het vastgestelde bedrag voor affectieschade. -/
@[artikel "6:107" 1, artikel "6:107" 5]
def Letselpost.bedrag (p : Letselpost) (aansprakelijk : Bool) (verweer : Nat → Nat) (gevraagd : Nat) : Nat := if p.vergoed aansprakelijk then verweer gevraagd else 0

/-! ## De gekwetste gaat voor (art. 6:107 lid 3 en 4) -/

/-- Art. 6:107 lid 3: of letsel "ernstig en blijvend" is. Een algemene maatregel van bestuur kan dat nader bepalen; zonder zo'n regel beslist het oordeel van de rechter. -/
@[artikel "6:107" 3]
def art6_107_lid3_ernstigEnBlijvend (volgensBesluit : Option Bool) (oordeel : Bool) : Bool := volgensBesluit.getD oordeel

/-- Art. 6:107 lid 4: aanspraken van derden gaan niet ten koste van de gekwetste. Uitkomst, als er maar een beperkt bedrag is te halen: wat de gekwetste krijgt en wat voor de derden overblijft. Art. 6 lid 2 WAM, dat voor de verzekeraar
van een motorrijtuig een eigen regel geeft, is niet uitgewerkt. -/
@[artikel "6:107" 4]
def art6_107_lid4_verdeling (beschikbaar gekwetste derden : Nat) : Nat × Nat := (min beschikbaar gekwetste, min (beschikbaar - gekwetste) derden)

/-- **Is er te weinig geld, dan krijgen de ouders pas iets als het kind alles heeft.** Dat geldt ook als het besluit hun de affectieschade toekent. -/
theorem art6_107_lid4_gekwetsteEerst (b g d : Nat) (h : (art6_107_lid4_verdeling b g d).2 ≠ 0) : (art6_107_lid4_verdeling b g d).1 = g := by
  unfold art6_107_lid4_verdeling at *; simp only at *; omega

/-- **Het besluit gaat voor het eigen oordeel over het letsel**, en zonder dat letsel is er voor een ouder geen affectieschade. -/
theorem art6_107_lid3_besluit (o : Bool) : (Letselpost.affectieschade .ouder (art6_107_lid3_ernstigEnBlijvend (some false) o)).vergoed true = false ∧
    (Letselpost.affectieschade .ouder (art6_107_lid3_ernstigEnBlijvend none o)).vergoed true = o := by cases o <;> decide

/-! ## Overlijden (art. 6:108) -/

/-- Wie levensonderhoud misloopt (art. 6:108 lid 1). -/
@[artikel "6:108" 1]
inductive OnderhoudGederfd where
  /-- a: echtgenoot (niet van tafel en bed gescheiden), geregistreerde partner of minderjarig kind. -/
  | partnerOfMinderjarigKind
  /-- b: ander bloed- of aanverwant. -/
  | verwant (voorzagErin rechterlijkVerplicht : Bool)
  /-- c: huisgenoot. `aannemelijk`: zonder het overlijden was het zo doorgegaan en hij kan niet genoeg voor zichzelf zorgen. -/
  | huisgenoot (alVoorDeGebeurtenis grotendeelsOnderhouden aannemelijk : Bool)
  /-- d: huisgenoot voor wie de overledene het huishouden deed. -/
  | huishouding (schadeDoorVervanging : Bool)
  deriving DecidableEq, Repr

/-- Art. 6:108 lid 1 onder a–d. -/
@[artikel "6:108" 1]
def OnderhoudGederfd.gerechtigd : OnderhoudGederfd → Bool
  | .partnerOfMinderjarigKind => true
  | .verwant v r => v || r
  | .huisgenoot a g n => a && g && n
  | .huishouding s => s

/-- Art. 6:108 lid 1: hoeveel gederfd levensonderhoud telt. Onder a "ten minste het bedrag van het hun krachtens de wet verschuldigde levensonderhoud"; de anderen hebben zo'n ondergrens niet. `gederfd`: de schade; bij c en d alleen "voor zover" is voldaan aan wat daar staat. -/
@[artikel "6:108" 1]
def OnderhoudGederfd.bedrag (w : OnderhoudGederfd) (gederfd wettelijkVerschuldigd : Nat) : Nat := match w with
  | .partnerOfMinderjarigKind => max gederfd wettelijkVerschuldigd
  | _ => if w.gerechtigd then gederfd else 0

/-- **Een minderjarig kind krijgt nooit minder dan het wettelijke levensonderhoud**, ook als de overledene in feite minder betaalde. Een meerderjarig kind krijgt wat het werkelijk misloopt. -/
theorem art6_108_lid1_ondergrens (g w : Nat) : w ≤ OnderhoudGederfd.partnerOfMinderjarigKind.bedrag g w ∧ g ≤ OnderhoudGederfd.partnerOfMinderjarigKind.bedrag g w ∧ OnderhoudGederfd.partnerOfMinderjarigKind.bedrag 10000 25000 = 25000 ∧
    (OnderhoudGederfd.verwant true false).bedrag g w = g ∧ (OnderhoudGederfd.verwant false false).bedrag g w = 0 := ⟨Nat.le_max_right _ _, Nat.le_max_left _ _, rfl, rfl, rfl⟩

/-- Wat een ander bij overlijden kan vragen (art. 6:108 lid 1–3). -/
@[artikel "6:108" 1, artikel "6:108" 2, artikel "6:108" 3]
inductive Overlijdenspost where
  | levensonderhoud (wie : OnderhoudGederfd)
  /-- Lid 2: kosten van lijkbezorging. `gedragen`: wat te zijnen laste kwam; `passend`: het bedrag dat "in overeenstemming" is "met de omstandigheden van de overledene". -/
  | lijkbezorging (gedragen passend : Nat)
  /-- Lid 3: affectieschade. -/
  | affectieschade (band : Naastenband)
  deriving DecidableEq, Repr

/-- Art. 6:108 lid 1–4: komt deze post voor vergoeding in aanmerking? Hoeveel, ook na een verweer (lid 5), zegt `Overlijdenspost.bedrag`. -/
@[artikel "6:108" 1, artikel "6:108" 2, artikel "6:108" 3]
def Overlijdenspost.vergoed (aansprakelijk : Bool) : Overlijdenspost → Bool
  | .levensonderhoud w => aansprakelijk && w.gerechtigd
  | .lijkbezorging k p => aansprakelijk && decide (0 < min k p)
  | .affectieschade b => aansprakelijk && b.isNaasteBijOverlijden

/-- Art. 6:108 lid 1–3 en 5: wat de aansprakelijke voor deze post betaalt. Kosten van lijkbezorging tellen "voor zover" zij passen (lid 2). Daarna gaat eraf wat hij met een verweer tegen de overledene had kunnen afweren (lid 5): `verweer` zegt wat er van een bedrag overblijft.
`gevraagd`: het gederfde levensonderhoud of het vastgestelde bedrag voor affectieschade. -/
@[artikel "6:108" 1, artikel "6:108" 2, artikel "6:108" 3, artikel "6:108" 5]
def Overlijdenspost.bedrag (p : Overlijdenspost) (aansprakelijk : Bool) (verweer : Nat → Nat) (gevraagd : Nat := 0) (wettelijkVerschuldigd : Nat := 0) : Nat :=
  if p.vergoed aansprakelijk then verweer (match p with
    | .levensonderhoud w => w.bedrag gevraagd wettelijkVerschuldigd
    | .lijkbezorging k p => min k p
    | .affectieschade _ => gevraagd) else 0

/-- **Van een te dure uitvaart wordt het passende deel vergoed, niet niets** (art. 6:108 lid 2: "voor zover"). Uitvaart € 20.000, waarvan € 8.000 past: € 8.000. Kostte zij € 5.000, dan is het € 5.000. Ook van een klein passend deel gaat niets verloren. -/
theorem art6_108_lid2_voorZover : (Overlijdenspost.lijkbezorging 2000000 800000).bedrag true id = 800000 ∧ (Overlijdenspost.lijkbezorging 500000 800000).bedrag true id = 500000 ∧
    (Overlijdenspost.lijkbezorging 2000000 800000).bedrag false id = 0 ∧ (Overlijdenspost.lijkbezorging 1 1).bedrag true id = 1 := by decide

/-- **Een verweer dat de vergoeding aan het slachtoffer verlaagt, verlaagt ook die aan de naasten** (art. 6:107 lid 5 en 6:108 lid 5). Blijft er door eigen schuld de helft over, dan geldt dat voor de kosten van een ouder, voor levensonderhoud, uitvaart en affectieschade. Wie geen recht heeft, zoals een verzekeraar, krijgt niets. -/
theorem naasten_zelfdeVerweer (v : Nat → Nat) (s w : Nat) : (Letselpost.kostenDerde false true).bedrag true v s = v s ∧ (Letselpost.kostenDerde false true).bedrag true (· / 2) 100000 = 50000 ∧
    (Overlijdenspost.levensonderhoud .partnerOfMinderjarigKind).bedrag true v s w = v (max s w) ∧ (Overlijdenspost.lijkbezorging 2000000 800000).bedrag true v = v 800000 ∧
    (Overlijdenspost.affectieschade .ouder).bedrag true v s = v s ∧ (Letselpost.kostenDerde true true).bedrag true v s = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 6:108 lid 6: het bedrag voor affectieschade bij overlijden, na aftrek van wat hij al kreeg toen het slachtoffer nog leefde. -/
@[artikel "6:108" 6]
def art6_108_lid6_nogTeBetalen (bedrag alOntvangen : Nat) : Nat := bedrag - alOntvangen

/-- **Overlijdt het slachtoffer later alsnog, dan wordt affectieschade niet dubbel betaald.** Samen krijgt de naaste het hoogste van de twee bedragen. -/
theorem art6_108_lid6_nietDubbel (b o : Nat) : o + art6_108_lid6_nogTeBetalen b o = max b o := by unfold art6_108_lid6_nogTeBetalen; omega

/-- **Een gebroken been geeft de ouders geen affectieschade, blijvend ernstig letsel en overlijden wel.** -/
theorem affectieschade_drempel : (Letselpost.affectieschade .ouder false).vergoed true = false ∧ (Letselpost.affectieschade .ouder true).vergoed true = true ∧
    (Overlijdenspost.affectieschade .ouder).vergoed true = true := by decide

/-- **Wie wel om de overledene gaf maar niet van hem leefde, krijgt geen levensonderhoud**, en wie van hem leefde, is daarom nog geen naaste. -/
theorem onderhoud_nietNaaste : (Overlijdenspost.levensonderhoud (.verwant false false)).vergoed true = false ∧
    (Overlijdenspost.levensonderhoud (.verwant true false)).vergoed true = true ∧ (Overlijdenspost.affectieschade (.ander false true)).vergoed true = false := by decide

/-- **Wie van tafel en bed is gescheiden, is geen naaste meer; een echtgenoot wel.** -/
theorem naaste_echtgenoot : (Naastenband.echtgenoot true).isNaaste = false ∧ (Naastenband.echtgenoot false).isNaaste = true := by decide

/-- **De ouder die ziekenhuisbezoeken betaalt, krijgt zijn kosten terug, zijn reisverzekeraar niet**, en ook hij niet als het kind ze zelf niet had kunnen vorderen. -/
theorem art6_107_kostenDerde : (Letselpost.kostenDerde false true).vergoed true = true ∧ (Letselpost.kostenDerde true true).vergoed true = false ∧ (Letselpost.kostenDerde false false).vergoed true = false ∧ (Letselpost.kostenDerde false true).vergoed false = false ∧
    (Letselpost.kostenDerde true false).vergoed false = false := by decide

/-- **De drie eisen voor een huisgenoot gelden samen, en alleen wie de begrafenis betaalde, krijgt iets terug.** -/
theorem art6_108_huisgenootEnUitvaart : ([(true, true, false), (true, false, true), (false, true, true), (true, true, true)].map fun (a, g, n) => (OnderhoudGederfd.huisgenoot a g n).gerechtigd) = [false, false, false, true] ∧
    (Overlijdenspost.lijkbezorging 500000 0).vergoed true = false ∧ (Overlijdenspost.lijkbezorging 0 500000).vergoed true = false ∧ (Overlijdenspost.lijkbezorging 500000 500000).vergoed false = false ∧ (Overlijdenspost.lijkbezorging 500000 500000).vergoed true = true := by decide

end Wetgeving.BurgerlijkWetboek
