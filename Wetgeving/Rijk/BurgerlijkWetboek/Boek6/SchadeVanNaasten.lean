import Basis.Verwijzing

/-!
# Burgerlijk Wetboek Boek 6, art. 6:107 en 6:108: schade van naasten bij letsel en overlijden

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

De bedragen voor affectieschade staan in een algemene maatregel van bestuur, die nog niet is uitgewerkt.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- De band met het slachtoffer "ten tijde van de gebeurtenis" (art. 6:107 lid 2 en 6:108 lid 4). -/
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
  /-- g: een ander. `zoNauw`: de band is zo nauw dat redelijkheid en billijkheid eisen dat hij als naaste geldt (open norm). -/
  | ander (zoNauw : Bool)
  deriving DecidableEq, Repr

/-- Art. 6:107 lid 2 en 6:108 lid 4: hij is een naaste. De twee lijsten zijn gelijk. -/
@[artikel "6:107" 2, artikel "6:108" 4]
def Naastenband.isNaaste : Naastenband → Bool
  | .echtgenoot g => !g
  | .levensgezel d | .zorgdeVoor d | .werdVerzorgdDoor d => d
  | .ouder | .kind => true
  | .ander n => n

/-- **Een broer of zus staat niet in de lijst.** Hij moet een bijzonder nauwe band aantonen, een ouder of kind niet. -/
theorem naaste_broer (n : Bool) : (Naastenband.ander n).isNaaste = n ∧ Naastenband.ouder.isNaaste = true ∧ Naastenband.kind.isNaaste = true := ⟨rfl, rfl, rfl⟩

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

/-- Art. 6:107 lid 1: de aansprakelijke moet deze post vergoeden. Verweren tegen het slachtoffer (lid 5) zitten in `aansprakelijk`. -/
@[artikel "6:107" 1, artikel "6:107" 5]
def Letselpost.vergoed (aansprakelijk : Bool) : Letselpost → Bool
  | .kostenDerde v z => aansprakelijk && !v && z
  | .affectieschade b e => aansprakelijk && b.isNaaste && e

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

/-- Wat een ander bij overlijden kan vragen (art. 6:108 lid 1–3). -/
@[artikel "6:108" 1, artikel "6:108" 2, artikel "6:108" 3]
inductive Overlijdenspost where
  | levensonderhoud (wie : OnderhoudGederfd)
  /-- Lid 2: kosten van lijkbezorging die hij droeg, passend bij de omstandigheden van de overledene. -/
  | lijkbezorging (droegKosten passend : Bool)
  /-- Lid 3: affectieschade. -/
  | affectieschade (band : Naastenband)
  deriving DecidableEq, Repr

/-- Art. 6:108 lid 1–5: de aansprakelijke moet deze post vergoeden. -/
@[artikel "6:108" 1, artikel "6:108" 2, artikel "6:108" 3, artikel "6:108" 5]
def Overlijdenspost.vergoed (aansprakelijk : Bool) : Overlijdenspost → Bool
  | .levensonderhoud w => aansprakelijk && w.gerechtigd
  | .lijkbezorging k p => aansprakelijk && k && p
  | .affectieschade b => aansprakelijk && b.isNaaste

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
    (Overlijdenspost.levensonderhoud (.verwant true false)).vergoed true = true ∧ (Overlijdenspost.affectieschade (.ander false)).vergoed true = false := by decide

/-- **Wie van tafel en bed is gescheiden, is geen naaste meer; een echtgenoot wel.** -/
theorem naaste_echtgenoot : (Naastenband.echtgenoot true).isNaaste = false ∧ (Naastenband.echtgenoot false).isNaaste = true := by decide

/-- **De ouder die ziekenhuisbezoeken betaalt, krijgt zijn kosten terug, zijn reisverzekeraar niet**, en ook hij niet als het kind ze zelf niet had kunnen vorderen. -/
theorem art6_107_kostenDerde : (Letselpost.kostenDerde false true).vergoed true = true ∧ (Letselpost.kostenDerde true true).vergoed true = false ∧ (Letselpost.kostenDerde false false).vergoed true = false ∧ (Letselpost.kostenDerde false true).vergoed false = false ∧
    (Letselpost.kostenDerde true false).vergoed false = false := by decide

/-- **De drie eisen voor een huisgenoot gelden samen, en alleen wie de begrafenis betaalde krijgt een passend bedrag terug.** -/
theorem art6_108_huisgenootEnUitvaart : ([(true, true, false), (true, false, true), (false, true, true), (true, true, true)].map fun (a, g, n) => (OnderhoudGederfd.huisgenoot a g n).gerechtigd) = [false, false, false, true] ∧
    (Overlijdenspost.lijkbezorging true false).vergoed true = false ∧ (Overlijdenspost.lijkbezorging false true).vergoed true = false ∧ (Overlijdenspost.lijkbezorging true true).vergoed false = false ∧ (Overlijdenspost.lijkbezorging true true).vergoed true = true := by decide

end Wetgeving.BurgerlijkWetboek
