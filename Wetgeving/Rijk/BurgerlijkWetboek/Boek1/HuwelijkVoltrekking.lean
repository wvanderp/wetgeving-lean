import Wetgeving.Rijk.WetOpDeIdentificatieplicht.H01.Documenten
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.BeedigdeVerklaring
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.HuwelijkVereisten
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.LatereVermeldingen

/-!
# Burgerlijk Wetboek Boek 1, titel 5, afdeling 2–4: melden, stuiten en voltrekken (art. 1:44–1:68)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

De beëdigde verklaring over de geboorte (art. 1:45) staat in `Boek1/BeedigdeVerklaring.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Het voornemen kenbaar maken (art. 1:44–1:49a) -/

/-- Wat de aanstaande echtgenoten aan de ambtenaar geven (art. 1:44 lid 1 onder a–j). -/
@[artikel "1:44" 1]
inductive Huwelijksgegeven where
  /-- a: persoonsgegevens, en de verklaring dat zij geen verwanten in de derde of vierde graad zijn of de beëdigde verklaring van art. 1:41a. -/
  | persoonEnVerwantschap
  /-- b: wie moet toestemmen, of het bewijs dat hij dat deed; de toestemming zelf mag ook nog bij de voltrekking worden gegeven. -/
  | toestemmingen
  /-- c: overlijdensgegevens van wie anders toestemming had moeten geven. -/
  | overledenToestemmers
  /-- d: ontbinding van eerdere huwelijken en partnerschappen. -/
  | eerdereRelaties
  /-- e: opheffing van een stuiting. -/
  | opgehevenStuiting
  /-- f: ontheffing of vergunning van de minister (art. 1:41 lid 2 en 1:66). -/
  | ontheffingMinister
  /-- g: vrijstelling van de wachttijd (art. 1:62). -/
  | vrijstellingWachttijd
  /-- h. -/
  | getuigen
  /-- i: verklaring tegen een schijnhuwelijk en over het verblijfsrecht. -/
  | geenSchijnhuwelijk
  /-- j. -/
  | gemeenteVanVoltrekking
  deriving DecidableEq, Repr

/-- Heeft deze aanstaande echtgenoot het Nederlanderschap of een sterk verblijfsrecht (art. 8 onder b, d of e Vw 2000)? -/
@[artikel "1:44" 1, artikel "1:58" 2]
def Aktepartner.sterk (p : Aktepartner) (op : Dag) : Bool := sterkVerblijfsrecht p.nederlander p.verblijf op

/-- Wat er in dit geval speelt. -/
@[artikel "1:44" 1]
structure Meldsituatie where
  voornemen : Huwelijksvoornemen
  /-- De dag waarop zij de gegevens verstrekken; niet de trouwdag. -/
  op : Dag
  /-- c: iemand die had moeten toestemmen, is overleden. -/
  toestemmerOverleden : Bool := false
  eerdereRelatie : Bool := false
  gestuit : Bool := false
  /-- Zij willen een gevolmachtigde sturen (art. 1:66). -/
  metGevolmachtigde : Bool := false
  vrijstellingVerkregen : Bool := false
  partnerEen : Aktepartner := ⟨true, { status := .andere }⟩
  partnerAnder : Aktepartner := ⟨true, { status := .andere }⟩
  deriving Repr

/-- Art. 1:44 lid 1 onder a tot en met j: welke gegevens zijn nodig? Toestemming is alleen bij curatele vereist (art. 1:37 en 1:38); een ontheffing alleen voor broers en zussen door adoptie (art.
1:41 lid 2). Het verblijfsrecht (onder i) telt zoals het bij de melding is; voor de trouwdag gaat de ambtenaar het opnieuw na (art. 1:58). -/
@[artikel "1:44" 1]
def Huwelijksgegeven.nodig (s : Meldsituatie) : Huwelijksgegeven → Bool
  | .persoonEnVerwantschap | .getuigen | .gemeenteVanVoltrekking => true
  | .toestemmingen => s.voornemen.een.curatele.isSome || s.voornemen.ander.curatele.isSome
  | .overledenToestemmers => s.toestemmerOverleden
  | .eerdereRelaties => s.eerdereRelatie
  | .opgehevenStuiting => s.gestuit
  | .ontheffingMinister => s.metGevolmachtigde || s.voornemen.verwantschappen.any fun b => b.doorAdoptie && b.weg.broerOfZus
  | .vrijstellingWachttijd => s.vrijstellingVerkregen
  | .geenSchijnhuwelijk => !(s.partnerEen.sterk s.op && s.partnerAnder.sterk s.op)

/-- De gegevens van art. 1:44 lid 1 onder a–j. -/
def Huwelijksgegeven.alle : List Huwelijksgegeven :=
  [.persoonEnVerwantschap, .toestemmingen, .overledenToestemmers, .eerdereRelaties, .opgehevenStuiting, .ontheffingMinister, .vrijstellingWachttijd, .getuigen,
   .geenSchijnhuwelijk, .gemeenteVanVoltrekking]

/-- Art. 1:44 lid 1 onder b: "Is de toestemming door de rechter verleend, dan verifieert de ambtenaar het bestaan daarvan bij de betrokken griffie". Welke toestemming is dat voor deze echtgenoot? Onder b geldt alleen "indien toestemming
tot het aangaan van een huwelijk is vereist", dus voor wie nu onder curatele staat; en gaf bij drank- of drugsmisbruik de curator zelf toestemming, dan komt het op die van de rechter niet aan. -/
@[artikel "1:44" 1]
def Aanstaande.teVerifierenToestemming (a : Aanstaande) : Option Rechterstoestemming :=
  if a.curatele.isNone || (a.curatele == some .drankOfDrugs && a.toestemmingCurator) then none else a.toestemmingKantonrechter

/-- Art. 1:44 lid 1 onder b: is uiterlijk op de trouwdag bij de griffie nagegaan dat elke rechterlijke toestemming die nodig is, bestaat? Dat kan pas vanaf de dag van de beschikking. -/
@[artikel "1:44" 1]
def Huwelijksvoornemen.griffieInOrde (h : Huwelijksvoornemen) (geraadpleegdOp : Option Dag) : Bool :=
  [h.een, h.ander].all fun a => a.teVerifierenToestemming.all fun t => geraadpleegdOp.any fun d => decide (t.beschikking ≤ d) && decide (d ≤ h.op.nr)

/-- Wat zij onder a over hun verwantschap verklaren. -/
@[artikel "1:44" 1]
inductive Verwantschapsverklaring where
  /-- "dat zij elkaar niet als bloedverwanten bestaan in de derde of vierde graad in de zijlinie". -/
  | nietVerwant
  /-- "een beëdigde verklaring als bedoeld in artikel 41a". -/
  | beedigd
  deriving DecidableEq, Repr

/-- Art. 1:44 lid 1 onder a: welke van de twee verklaringen hoort bij dit paar? -/
@[artikel "1:44" 1]
def Huwelijksvoornemen.verwantschapsverklaring (h : Huwelijksvoornemen) : Verwantschapsverklaring := if h.verklaringNodig then .beedigd else .nietVerwant

/-- Wat zij bij de melding aan de ambtenaar geven. -/
@[artikel "1:44" 1]
structure Meldingsstukken where
  gegevens : List Huwelijksgegeven
  verwantschap : Verwantschapsverklaring := .nietVerwant
  deriving DecidableEq, Repr

/-- Art. 1:44 lid 1: is de melding rond? Alle gegevens die nodig zijn, zijn verstrekt, zij gaven de juiste verklaring over hun verwantschap, naaste verwanten in de zijlijn ieder onder ede
(art. 1:41a). Dat de ambtenaar een rechterlijke toestemming nog bij de griffie moet nagaan, is zijn taak en geen gegeven dat het paar verstrekt; zie `Huwelijksdossier.vrij`. -/
@[artikel "1:44" 1, artikel "1:41a"]
def Meldsituatie.rond (s : Meldsituatie) (m : Meldingsstukken) : Bool :=
  (Huwelijksgegeven.alle.filter (·.nodig s)).all m.gegevens.contains && m.verwantschap == s.voornemen.verwantschapsverklaring && (m.verwantschap == .nietVerwant || s.voornemen.beidenVerklaard)

/-- De dag waarop het voornemen "kenbaar is gemaakt", waarop de termijnen van art. 1:46, 1:49 lid 2 en 1:62 beginnen. Gekozen lezing: pas als de melding rond is, want de gegevens worden verstrekt
"ten behoeve van het kenbaar maken". Andere lezing: ook een onvolledige melding telt. -/
@[artikel "1:44" 1, artikel "1:46", artikel "1:62" 1]
def Meldsituatie.kenbaarOp (s : Meldsituatie) (m : Meldingsstukken) : Option Dag := if s.rond m then some s.op else none

/-- **Een Nederlander die met iemand zonder sterk verblijfsrecht trouwt, verklaart dat het geen schijnhuwelijk is; twee Nederlanders niet.** Het verblijfsrecht bij de melding beslist: een
vergunning onder b die pas voor de trouwdag van 9 maart ingaat, helpt niet, en een die dan al is verlopen, wel. -/
theorem art1_44_schijnverklaring :
    let h : Huwelijksvoornemen := { een := { geboren := ⟨1990, 1, 1⟩ }, ander := { geboren := ⟨1991, 1, 1⟩ }, op := ⟨2024, 3, 9⟩ }
    let gewoon : List Huwelijksgegeven := [.persoonEnVerwantschap, .getuigen, .gemeenteVanVoltrekking]
    let gemeld := Datum.nr ⟨2024, 2, 9⟩
    let s (v : Vreemdelingenwet2000.Verblijf) : Meldsituatie := { voornemen := h, op := gemeld, partnerAnder := ⟨false, v⟩ }
    let vergund (vanaf : Datum) (tot : Option Dag) : Vreemdelingenwet2000.Verblijf := { status := .andere, vergunningen := [{ soort := .regulierOnbepaald, vanaf := vanaf.nr, tot := tot }] }
    ({ voornemen := h, op := gemeld } : Meldsituatie).rond { gegevens := gewoon } = true ∧ (s { status := .andere }).rond { gegevens := gewoon } = false ∧
      (s { status := .andere }).rond { gegevens := .geenSchijnhuwelijk :: gewoon } = true ∧ (s (vergund ⟨2024, 3, 1⟩ none)).rond { gegevens := gewoon } = false ∧
      (s (vergund ⟨2023, 3, 1⟩ (some (Datum.nr ⟨2024, 3, 1⟩)))).rond { gegevens := gewoon } = true := by decide +kernel

/-- **Welke stukken nog meer nodig zijn, hangt van het geval af** (art. 1:44 lid 1 onder b, c, e, f en g): de toestemming alleen bij curatele, een ontheffing alleen voor broer en zus door adoptie
of bij een gevolmachtigde, en de rest alleen als het speelt. -/
theorem art1_44_lid1_naargelang :
    let h : Huwelijksvoornemen := { een := { geboren := ⟨1990, 1, 1⟩ }, ander := { geboren := ⟨1991, 1, 1⟩ }, op := ⟨2024, 2, 9⟩ }
    let s : Meldsituatie := { voornemen := h, op := 0 }
    let extra (s : Meldsituatie) := Huwelijksgegeven.alle.filter fun g => g.nodig s && !g.nodig { voornemen := h, op := 0 }
    let verwant (w : Verwantschap) (adoptie : Bool) : Meldsituatie := { s with voornemen := { h with verwantschappen := [{ weg := w, doorAdoptie := adoptie }] } }
    extra { s with voornemen := { h with ander := { h.ander with curatele := some .drankOfDrugs } } } = [.toestemmingen] ∧
      extra { s with voornemen := { h with een := { h.een with curatele := some .toestand } } } = [.toestemmingen] ∧
      extra { s with toestemmerOverleden := true } = [.overledenToestemmers] ∧ extra { s with eerdereRelatie := true } = [.eerdereRelaties] ∧ extra { s with gestuit := true } = [.opgehevenStuiting] ∧
      extra { s with metGevolmachtigde := true } = [.ontheffingMinister] ∧ extra (verwant ⟨1, 1⟩ true) = [.ontheffingMinister] ∧ extra (verwant ⟨1, 1⟩ false) = [] ∧ extra (verwant ⟨0, 1⟩ true) = [] ∧
      extra { s with vrijstellingVerkregen := true } = [.vrijstellingWachttijd] := by decide +kernel

/-- **Neef en nicht die alleen melden dat zij geen verwanten zijn, of van wie er maar een onder ede verklaarde, hebben hun voornemen nog niet kenbaar gemaakt**; de wachttijd loopt dan niet. -/
theorem art1_44_neefEnNicht :
    let s (een ander : Option Toestemmingsverklaring) : Meldsituatie :=
      { voornemen := { een := { geboren := ⟨1990, 1, 1⟩, verklaring41a := een }, ander := { geboren := ⟨1991, 1, 1⟩, verklaring41a := ander }, op := ⟨2024, 3, 9⟩,
                       verwantschappen := [{ weg := ⟨2, 2⟩ }] }, op := 100 }
    let m : Meldingsstukken := { gegevens := Huwelijksgegeven.alle, verwantschap := .beedigd }
    (s none none).kenbaarOp { m with verwantschap := .nietVerwant } = none ∧ (s (some {}) none).kenbaarOp m = none ∧ (s (some {}) (some {})).kenbaarOp m = some 100 ∧
      (s (some {}) (some {})).kenbaarOp { m with gegevens := [.persoonEnVerwantschap] } = none := by decide +kernel

/-- **Wie bij de melding moet zweren, mag niet trouwen zolang niet allebei dat hebben gedaan.** -/
theorem art1_44_beedigd (h : Huwelijksvoornemen) (n : h.verwantschapsverklaring = .beedigd) (v : h.beidenVerklaard = false) : h.magTrouwen = false := by
  have k : h.verwantschappen.any (art1_41a_verboden ·.weg false) = true := by
    cases c : h.verklaringNodig <;> simp_all [Huwelijksvoornemen.verwantschapsverklaring, Huwelijksvoornemen.verklaringNodig]
  simp only [Huwelijksvoornemen.magTrouwen, Huwelijksvoornemen.beletselen, v, k]
  simp

/-- Art. 1:44 lid 2 en 1:80g lid 1, tweede zin: wonen beide partners buiten Nederland en is ten minste een van hen Nederlander, dan kunnen zij alleen in Den Haag terecht. -/
@[artikel "1:44" 2, artikel "1:80g" 1]
def alleenInDenHaag (eenIsNederlander beidenWonenBuitenNederland : Bool) : Bool := eenIsNederlander && beidenWonenBuitenNederland

/-- Art. 1:44 lid 1 en 2: het voornemen melden kan als een van beiden Nederlander is of hier zijn gewone verblijfplaats heeft. Lid 1 zegt niet bij welke gemeente; lid 2 wijst voor een paar met een
Nederlander dat in het buitenland woont Den Haag aan. -/
@[artikel "1:44" 1, artikel "1:44" 2]
def art1_44_melden (eenIsNederlander eenVerblijftInNederland beidenWonenBuitenNederland : Bool) (gemeente : String) : Bool :=
  (eenIsNederlander || eenVerblijftInNederland) && (!alleenInDenHaag eenIsNederlander beidenWonenBuitenNederland || gemeente == "'s-Gravenhage")

/-- **Alleen wie een Nederlander in het paar heeft, moet vanuit het buitenland naar Den Haag.** Twee vreemdelingen die elders hun woonplaats hebben, maar van wie er een hier gewoonlijk verblijft,
melden zich waar zij willen; zonder gewone verblijfplaats hier kunnen zij niet melden. -/
theorem art1_44_lid2_waar (g : String) (v : Bool) :
    art1_44_melden true v true g = (g == "'s-Gravenhage") ∧ art1_44_melden true v false g = true ∧ art1_44_melden false v true g = v := by
  cases v <;> simp [art1_44_melden, alleenInDenHaag]

/-- Een verklaring van de aanstaande echtgenoten over het overlijden van iemand die anders had moeten toestemmen. -/
@[artikel "1:45a"]
structure Overlijdensverklaring where
  /-- De gegevens van art. 1:44 lid 1 onder c kunnen niet worden geverifieerd. -/
  nietVerifieerbaar : Bool := true
  /-- Zij zijn niet in staat de akte van overlijden over te leggen. -/
  geenAkteMogelijk : Bool := true
  beedigd : Bool := true
  /-- Afgelegd "jegens de ambtenaar van de burgerlijke stand ten overstaan van wie het huwelijk zal worden voltrokken". -/
  bijHuwelijksambtenaar : Bool := true
  deriving DecidableEq, Repr

/-- Art. 1:45a, eerste zin: telt de verklaring? -/
@[artikel "1:45a"]
def Overlijdensverklaring.geldig (v : Overlijdensverklaring) : Bool := v.nietVerifieerbaar && v.geenAkteMogelijk && v.beedigd && v.bijHuwelijksambtenaar

/-- Verklaringen waarvan de huwelijksakte melding maakt. -/
@[artikel "1:45" 2, artikel "1:45a"]
inductive Aktemelding where
  | geboorteverklaring
  | overlijdensverklaring
  deriving DecidableEq, Repr

/-- Art. 1:45 lid 2 en 1:45a, tweede zin: wat de ambtenaar in de huwelijksakte meldt. -/
@[artikel "1:45" 2, artikel "1:45a"]
def aktemeldingen (geboorte : List Art1_45_Verklaring) (overlijden : List Overlijdensverklaring) : List Aktemelding :=
  (if geboorte.any art1_45_lid2_vermelden then [.geboorteverklaring] else []) ++ (if overlijden.any (·.geldig) then [.overlijdensverklaring] else [])

/-- **Een verklaring zonder eed, of bij de ambtenaar van een andere gemeente, vervangt geen overlijdensakte**, en wie de akte wel kan krijgen, kan niet met een verklaring volstaan. Een goede
verklaring staat in de huwelijksakte. -/
theorem art1_45a_alleenBeedigd (v : Overlijdensverklaring) :
    { v with beedigd := false }.geldig = false ∧ { v with bijHuwelijksambtenaar := false }.geldig = false ∧ { v with geenAkteMogelijk := false }.geldig = false ∧
      { v with nietVerifieerbaar := false }.geldig = false ∧ aktemeldingen [] [{}] = [.overlijdensverklaring] := by
  simp [Overlijdensverklaring.geldig, aktemeldingen]

/-- **Zonder verklaring over een overlijden meldt de akte er geen**, en één goede verklaring komt erin, ook als er een ongeldige naast ligt. -/
theorem art1_45a_welkeInDeAkte (g : List Art1_45_Verklaring) (v : Overlijdensverklaring) :
    Aktemelding.overlijdensverklaring ∉ aktemeldingen g [] ∧ Aktemelding.overlijdensverklaring ∈ aktemeldingen g [{ v with beedigd := false }, {}] := by
  cases h : g.any art1_45_lid2_vermelden <;> simp [aktemeldingen, Overlijdensverklaring.geldig, h]

/-- Art. 1:62 lid 1: de eerste dag waarop getrouwd mag worden: de veertiende na de melding. Vrijstelling van het openbaar ministerie om gewichtige redenen (lid 2) neemt
de wachttijd weg. -/
@[artikel "1:62" 1, artikel "1:62" 2]
def art1_62_vanaf (gemeld : Dag) (vrijstelling : Bool) : Dag := if vrijstelling then gemeld else gemeld + 14

/-- Is het op deze dag nog geen `maanden` geleden, "te rekenen vanaf de datum waarop het voornemen [...] kenbaar is gemaakt"? Zo tellen art. 1:46 en 1:49 lid 2 allebei. Gekozen lezing: de dag van
de melding telt mee, dus op dezelfde datum is de termijn om, net als bij art. 1:19k lid 3. Andere lezing: op die datum kan het nog. -/
@[artikel "1:46", artikel "1:49" 2]
def binnenVanafMelding (gemeld : Dag) (maanden : Nat) (op : Dag) : Bool := decide (op < Kalender.maandenLater gemeld maanden)

/-- Mag op deze dag worden getrouwd, wat de termijnen betreft? Art. 1:46: binnen een jaar; daarna moet het voornemen opnieuw worden gemeld. Art. 1:62: niet voor de wachttijd om is. -/
@[artikel "1:46", artikel "1:62"]
def binnenHuwelijksvenster (gemeld op : Dag) (vrijstelling : Bool := false) : Bool :=
  decide (art1_62_vanaf gemeld vrijstelling ≤ op) && binnenVanafMelding gemeld 12 op

/-- **Wie op 9 februari 2024 meldt, kan trouwen van 23 februari 2024 tot en met 8 februari 2025.** -/
theorem art1_46_62_venster :
    let mag (d : Datum) := binnenHuwelijksvenster (Datum.nr ⟨2024, 2, 9⟩) d.nr
    mag ⟨2024, 2, 22⟩ = false ∧ mag ⟨2024, 2, 23⟩ = true ∧ mag ⟨2025, 2, 8⟩ = true ∧ mag ⟨2025, 2, 9⟩ = false := by decide +kernel

/-- Art. 1:48: wil iemand hertrouwen die gezag heeft over kinderen "uit een vorig huwelijk", dan laat de ambtenaar dat "onverwijld" weten aan de rechtbank van de woonplaats van die ouder.
`gaatAan`: wat hij wil aangaan. `gezagOverKinderenUit`: uit welke eerdere banden de kinderen komen over wie hij gezag heeft. Bij een huwelijk telt naar de letter alleen een vorig huwelijk. Op een
partnerschap is het artikel van overeenkomstige toepassing (art. 1:80a lid 5). Gekozen lezing: daar telt ook een vorig partnerschap. Andere lezing: ook daar telt alleen een vorig huwelijk. -/
@[artikel "1:48", artikel "1:80a" 5]
def art1_48_kennisgeving (gaatAan : Bandsoort) (gezagOverKinderenUit : List Bandsoort) : Bool :=
  gezagOverKinderenUit.any fun vorig => vorig == .huwelijk || gaatAan == .partnerschap

/-- **Trouwt een ouder met kinderen uit een eerder partnerschap, dan hoort de rechtbank het naar de letter niet**; laat hij zich opnieuw registreren, dan wel. Met kinderen uit een eerder huwelijk
hoort zij het altijd, en zonder gezag over zulke kinderen nooit. -/
theorem art1_48_naPartnerschap (b : Bandsoort) :
    art1_48_kennisgeving .huwelijk [.partnerschap] = false ∧ art1_48_kennisgeving .partnerschap [.partnerschap] = true ∧ art1_48_kennisgeving b [.partnerschap, .huwelijk] = true ∧
      art1_48_kennisgeving b [] = false := by cases b <;> decide

/-- Wat verloofden met elkaar hebben afgesproken. -/
@[artikel "1:49" 1]
inductive Trouwbeding where
  /-- De ander kan het huwelijk afdwingen. -/
  | moetTrouwen
  /-- Wie de belofte niet nakomt, betaalt dit bedrag. -/
  | schadevergoeding (bedrag : Nat)
  /-- Iets waar art. 1:49 niet over gaat, zoals wie een gekochte ring houdt. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 1:49 lid 1: trouwbeloften geven geen recht op een huwelijk of op schadevergoeding; "alle afwijkende bedingen zijn nietig". -/
@[artikel "1:49" 1]
def Trouwbeding.nietig : Trouwbeding → Bool
  | .moetTrouwen | .schadevergoeding _ => true
  | .ander => false

/-- Een trouwbelofte en wat ervan kwam. -/
@[artikel "1:49" 1, artikel "1:49" 2]
structure Trouwbelofte where
  /-- De dag waarop het voornemen bij de ambtenaar is gemeld. -/
  gemeld : Option Dag := none
  nagekomen : Bool := false
  /-- Lid 2: de niet-nakoming "kan" grond opleveren; of dat hier zo is, beslist de rechter. -/
  grondVolgensRechter : Bool := true
  /-- De werkelijke vermogensverliezen. -/
  verlies : Nat
  gederfdeWinst : Nat := 0
  bedingen : List Trouwbeding := []
  deriving DecidableEq, Repr

/-- Kan de een van de ander eisen dat hij trouwt? -/
@[artikel "1:49" 1]
def Trouwbelofte.huwelijkAfdwingbaar (b : Trouwbelofte) : Bool := (b.bedingen.filter (!·.nietig)).contains .moetTrouwen

/-- Art. 1:49 lid 1 en 2: wat bij een vordering op deze dag kan worden toegewezen. Alleen als de belofte na de melding niet is nagekomen: het werkelijke verlies, "zonder dat daarbij enige
winstderving in aanmerking komt", en binnen achttien maanden "te rekenen vanaf de datum waarop het voornemen kenbaar is gemaakt". Een nietig beding geeft niets. -/
@[artikel "1:49" 1, artikel "1:49" 2]
def Trouwbelofte.toewijsbaar (b : Trouwbelofte) (gevorderd : Dag) : Nat :=
  (if !b.nagekomen && b.grondVolgensRechter && b.gemeld.any (fun d => decide (d ≤ gevorderd) && binnenVanafMelding d 18 gevorderd) then b.verlies else 0) +
    ((b.bedingen.filter (!·.nietig)).map fun | .schadevergoeding x => x | _ => 0).sum

/-- **Een afgesproken boete voor wie niet trouwt, levert nooit iets op**, en het huwelijk zelf is nooit af te dwingen. Voor de melding, of als de belofte is nagekomen, is er niets te vorderen;
gederfde winst telt nooit. -/
theorem art1_49_lid1_boete (b : Trouwbelofte) (boete winst : Nat) (op : Dag) :
    { b with bedingen := .schadevergoeding boete :: b.bedingen }.toewijsbaar op = b.toewijsbaar op ∧ b.huwelijkAfdwingbaar = false ∧
      { b with gemeld := none, bedingen := [] }.toewijsbaar op = 0 ∧ { b with nagekomen := true, bedingen := [] }.toewijsbaar op = 0 ∧
      { b with grondVolgensRechter := false, bedingen := [] }.toewijsbaar op = 0 ∧ { b with gederfdeWinst := winst }.toewijsbaar op = b.toewijsbaar op := by
  refine ⟨by simp [Trouwbelofte.toewijsbaar, Trouwbeding.nietig], ?_, by simp [Trouwbelofte.toewijsbaar], by simp [Trouwbelofte.toewijsbaar], by simp [Trouwbelofte.toewijsbaar], rfl⟩
  simp [Trouwbelofte.huwelijkAfdwingbaar, Trouwbeding.nietig]

/-- **Alleen bedingen die van art. 1:49 afwijken, zijn nietig**: een afspraak over de ring blijft gelden, maar voegt aan een vordering op grond van dit artikel niets toe. -/
theorem art1_49_lid1_ring (b : Trouwbelofte) (boete : Nat) (op : Dag) :
    [Trouwbeding.moetTrouwen, .schadevergoeding boete, .ander].filter (!·.nietig) = [.ander] ∧ { b with bedingen := .ander :: b.bedingen }.toewijsbaar op = b.toewijsbaar op := by
  simp [Trouwbeding.nietig, Trouwbelofte.toewijsbaar]

/-- **De vordering loopt vanaf de melding, niet vanaf het afhaken.** Gemeld op 9 februari 2024: de laatste trouwdag is 8 februari 2025, en wie dan wordt verlaten, kan nog tot en met 8 augustus
2025 vorderen. Voor de melding kan het nog niet, op de dag zelf wel. -/
theorem art1_49_vanafMelding :
    let gemeld := Datum.nr ⟨2024, 2, 9⟩
    let som (d : Datum) := ({ gemeld := some gemeld, verlies := 100, gederfdeWinst := 50 } : Trouwbelofte).toewijsbaar d.nr
    binnenHuwelijksvenster gemeld (Datum.nr ⟨2025, 2, 8⟩) = true ∧ binnenHuwelijksvenster gemeld (Datum.nr ⟨2025, 2, 9⟩) = false ∧ som ⟨2025, 2, 8⟩ = 100 ∧
      som ⟨2025, 8, 8⟩ = 100 ∧ som ⟨2025, 8, 9⟩ = 0 ∧ som ⟨2024, 2, 8⟩ = 0 ∧ som ⟨2024, 2, 9⟩ = 100 := by decide +kernel

/-- Wie de verklaring van huwelijksbevoegdheid afgeeft (art. 1:49a lid 2). -/
@[artikel "1:49a" 2]
inductive AfgeverBevoegdheid where
  | ambtenaarWoonplaats
  | ambtenaarLaatsteWoonplaats
  | diplomatiekeVertegenwoordiging
  deriving DecidableEq, Repr

@[artikel "1:49a" 1, artikel "1:49a" 2]
def art1_49a_afgever (woontInNederland woondeInNederland : Bool) : AfgeverBevoegdheid :=
  if woontInNederland then .ambtenaarWoonplaats else if woondeInNederland then .ambtenaarLaatsteWoonplaats else .diplomatiekeVertegenwoordiging

/-- **Een emigrant vraagt de verklaring in zijn laatste Nederlandse woonplaats, niet bij de ambassade**; die is er alleen voor wie nooit in Nederland heeft gewoond. -/
theorem art1_49a_lid2_ambassade (nu ooit : Bool) : art1_49a_afgever nu ooit = .diplomatiekeVertegenwoordiging ↔ nu = false ∧ ooit = false := by
  cases nu <;> cases ooit <;> decide

/-- De gegevens die de bevoegde autoriteit nagaat. -/
@[artikel "1:49a" 3]
inductive Bevoegdheidsgegeven where
  | uitMelding (g : Huwelijksgegeven)
  /-- De verklaring van art. 1:45. -/
  | geboorteverklaring
  /-- De verklaring van art. 1:45a. -/
  | overlijdensverklaring
  deriving DecidableEq, Repr

/-- Art. 1:49a lid 3: wat moet worden nagegaan: de gegevens "vermeld in artikel 44, eerste lid, onder a, b, c, d en f", voor zover die in dit geval nodig zijn, "en zo nodig" die van art. 1:45 en
1:45a. **Het lid noemt ook "artikel 27b", maar dat gaat over de griffier die een beschikking verstuurt**; dat blijft hier buiten. -/
@[artikel "1:49a" 3]
def Meldsituatie.nagaan (s : Meldsituatie) (geboorteverklaring overlijdensverklaring : Bool) : List Bevoegdheidsgegeven :=
  (([.persoonEnVerwantschap, .toestemmingen, .overledenToestemmers, .eerdereRelaties, .ontheffingMinister] : List Huwelijksgegeven).filter (·.nodig s)).map .uitMelding ++
    (if geboorteverklaring then [.geboorteverklaring] else []) ++ (if overlijdensverklaring then [.overlijdensverklaring] else [])

/-- Een verzoek om een verklaring van huwelijksbevoegdheid. -/
@[artikel "1:49a" 1, artikel "1:49a" 3]
structure Bevoegdheidsverzoek where
  nederlander : Bool := true
  /-- "op zijn verzoek". -/
  zelfVerzocht : Bool := true
  /-- Hij wil "buiten Nederland een huwelijk" aangaan. -/
  trouwtBuitenNederland : Bool := true
  situatie : Meldsituatie
  geboorteverklaring : Bool := false
  overlijdensverklaring : Bool := false
  nagegaan : List Bevoegdheidsgegeven
  deriving Repr

/-- Art. 1:49a lid 1 en 3: een Nederlander die buiten Nederland wil trouwen, krijgt op zijn verzoek de verklaring, als alle gegevens zijn nagegaan en er naar Nederlands recht geen beletsel is. Zij
volgt het model bij de Overeenkomst van München van 5 september 1980. De geldigheid (lid 4) staat bij `art1_49a_geldig`. -/
@[artikel "1:49a" 1, artikel "1:49a" 3]
def Bevoegdheidsverzoek.afgeven (v : Bevoegdheidsverzoek) : Bool :=
  v.nederlander && v.zelfVerzocht && v.trouwtBuitenNederland && (v.situatie.nagaan v.geboorteverklaring v.overlijdensverklaring).all v.nagegaan.contains && v.situatie.voornemen.magTrouwen

/-- **Wie in Utrecht trouwt, of er niet om vraagt, krijgt geen verklaring van huwelijksbevoegdheid**, en wie eerder getrouwd was pas als de ontbinding is nagegaan. -/
theorem art1_49a_wanneer :
    let h : Huwelijksvoornemen := { een := { geboren := ⟨1990, 1, 1⟩ }, ander := { geboren := ⟨1991, 1, 1⟩ }, op := ⟨2024, 2, 9⟩ }
    let v : Bevoegdheidsverzoek := { situatie := { voornemen := h, op := 0 }, nagegaan := [.uitMelding .persoonEnVerwantschap] }
    v.afgeven = true ∧ { v with trouwtBuitenNederland := false }.afgeven = false ∧ { v with zelfVerzocht := false }.afgeven = false ∧ { v with nederlander := false }.afgeven = false ∧
      { v with situatie := { voornemen := h, op := 0, eerdereRelatie := true } }.afgeven = false ∧ { v with geboorteverklaring := true }.afgeven = false ∧ { v with nagegaan := [] }.afgeven = false := by
  decide +kernel

/-- Een tijdstip: de dag en de minuut van die dag. -/
@[artikel "1:49a" 4]
structure Afgiftetijdstip where
  dag : Dag
  minuut : Nat
  deriving DecidableEq, Repr

/-- Is `a` eerder dan `b`? -/
@[artikel "1:49a" 4]
def Afgiftetijdstip.voor (a b : Afgiftetijdstip) : Bool := decide (a.dag < b.dag) || (a.dag == b.dag && decide (a.minuut < b.minuut))

/-- Art. 1:49a lid 4: de verklaring is, "te rekenen van het tijdstip van afgifte, gedurende zes maanden geldig". Zij vervalt dus op hetzelfde uur, zes maanden later. -/
@[artikel "1:49a" 4]
def art1_49a_geldig (afgifte op : Afgiftetijdstip) : Bool := !op.voor afgifte && op.voor { afgifte with dag := Kalender.maandenLater afgifte.dag 6 }

/-- **Een verklaring van 10 januari, twee uur 's middags, is op 10 juli om tien uur 's ochtends nog geldig en om twee uur niet meer.** Een attestatie de vita van dezelfde dag, die telt vanaf de
"datum" van afgifte, is die hele dag niet meer geldig (art. 1:19k lid 3). -/
theorem art1_49a_tijdstip :
    let januari := Datum.nr ⟨2026, 1, 10⟩
    let juli := Datum.nr ⟨2026, 7, 10⟩
    art1_49a_geldig ⟨januari, 840⟩ ⟨juli, 600⟩ = true ∧ art1_49a_geldig ⟨januari, 840⟩ ⟨juli, 840⟩ = false ∧ art1_49a_geldig ⟨januari, 840⟩ ⟨januari, 840⟩ = true ∧
      art1_49a_geldig ⟨januari, 840⟩ ⟨januari, 839⟩ = false ∧ art1_19k_geldig januari juli = false := by decide +kernel

/-! ## Stuiting (art. 1:50–1:57) -/

/-- Art. 1:50, 1:51 lid 2 en 1:53: gronden om te stuiten. -/
@[artikel "1:50", artikel "1:51" 2, artikel "1:53" 1, artikel "1:53" 2, artikel "1:53" 3]
inductive Stuitingsgrond where
  /-- Er is een beletsel van art. 1:31–1:42. -/
  | beletsel (b : Huwelijksbeletsel)
  /-- Zij zullen niet beiden hun vrije toestemming geven. `dwangGebleken`: "genoegzaam is gebleken" dat een van hen onder invloed van dwang trouwt (art. 1:53 lid 3). -/
  | geenVrijeToestemming (dwangGebleken : Bool)
  /-- Gericht op toelating tot Nederland. -/
  | schijnhuwelijk
  /-- Art. 1:51 lid 2: het huwelijk "zou klaarblijkelijk het ongeluk veroorzaken" van deze partij, en "de andere aanstaande echtgenoot" staat onder curatele. -/
  | ongeluk (van : Huwelijkspartij) (andereOnderCuratele : Bool)
  deriving DecidableEq, Repr

/-- Wie wil stuiten. -/
@[artikel "1:51" 1, artikel "1:51" 2, artikel "1:52", artikel "1:53"]
inductive Opposant where
  /-- Bloedverwant van deze aanstaande echtgenoot. -/
  | bloedverwant (v : Verwantschap) (van : Huwelijkspartij)
  | curator (van : Huwelijkspartij)
  /-- Art. 1:52: met een van beiden nu verbonden door een huwelijk of een geregistreerd partnerschap. -/
  | huidigePartner (band : Bandsoort)
  | openbaarMinisterie
  | ander
  deriving DecidableEq, Repr

/-- Het beletsel dat een bestaande band oplevert (art. 1:33 en 1:42). -/
@[artikel "1:33", artikel "1:42", artikel "1:52", artikel "1:69" 2]
def Bandsoort.beletsel : Bandsoort → Huwelijksbeletsel
  | .huwelijk => .alGehuwd
  | .partnerschap => .alGeregistreerd

/-- Beletselen waarbij het openbaar ministerie moet stuiten (art. 1:53 lid 1: art. 1:31–1:33, 1:41 en 1:42). -/
@[artikel "1:53" 1]
def Huwelijksbeletsel.omMoetStuiten : Huwelijksbeletsel → Bool
  | .leeftijd | .stoornis | .alGehuwd | .naasteVerwant | .alGeregistreerd => true
  | _ => false

/-- Beletselen waarbij de ambtenaar niet mag meewerken, ook zonder stuiting (art. 1:57: ook art. 1:41a). -/
@[artikel "1:57"]
def Huwelijksbeletsel.ambtenaarWeigert : Huwelijksbeletsel → Bool
  | .verreVerwant => true
  | b => b.omMoetStuiten

/-- **Een ontbrekende toestemming bij curatele staat in geen van beide lijsten.** Art. 1:37 en 1:38 verbieden dat huwelijk, maar art. 1:53 verplicht het openbaar ministerie niet te
stuiten en art. 1:57 verbiedt de ambtenaar niet mee te werken. Verder is de lijst van de ambtenaar alleen art. 1:41a langer. -/
theorem art1_57_curateleOntbreekt :
    (∀ b : Huwelijksbeletsel, b.ambtenaarWeigert = (b.omMoetStuiten || b == .verreVerwant)) ∧
      Huwelijksbeletsel.toestemmingCurateleToestand.ambtenaarWeigert = false ∧ Huwelijksbeletsel.toestemmingCurateleToestand.omMoetStuiten = false := by
  refine ⟨fun b => ?_, rfl, rfl⟩; cases b <;> rfl

/-- Art. 1:53 lid 1: moet het openbaar ministerie stuiten? Alleen wegens een beletsel dat het "bekend is". -/
@[artikel "1:53" 1]
def art1_53_moetStuiten (bekend : List Huwelijksbeletsel) : Bool := bekend.any (·.omMoetStuiten)

/-- Waar de ambtenaar aan meewerkt. -/
@[artikel "1:57", artikel "1:80a" 4]
inductive Medewerking where
  | voltrekking
  /-- "daaraan voorafgaande formaliteiten", zoals de melding. -/
  | voorafgaandeFormaliteit
  deriving DecidableEq, Repr

/-- Art. 1:57: mag de ambtenaar meewerken met wat hem "bekend is"? Het verbod geldt voor de voltrekking en voor wat eraan voorafgaat, "ook al zou geen stuiting hebben plaatsgehad". -/
@[artikel "1:57"]
def art1_57_magMeewerken (bekend : List Huwelijksbeletsel) (_waaraan : Medewerking) : Bool := !bekend.any (·.ambtenaarWeigert)

/-- **Wie van niets weet, hoeft niet te stuiten of te weigeren.** Weet de ambtenaar dat een van beiden zestien is, dan mag hij ook de melding niet behandelen. -/
theorem art1_53_57_bekend (b : Huwelijksbeletsel) (w : Medewerking) :
    art1_53_moetStuiten [] = false ∧ art1_57_magMeewerken [] w = true ∧ art1_53_moetStuiten [b] = b.omMoetStuiten ∧ art1_57_magMeewerken [b] w = !b.ambtenaarWeigert ∧
      art1_57_magMeewerken [.leeftijd] .voorafgaandeFormaliteit = false := by
  simp [art1_53_moetStuiten, art1_57_magMeewerken]
  rfl

/-- Art. 1:51–1:53: mag deze persoon op deze grond stuiten? Familie in de rechte lijn, broers, zussen en curatoren van een van beiden bij een beletsel; bij dreigend ongeluk alleen die van de
partij die het treft. Wie al met een van beiden is verbonden, "op grond van het bestaan van dat huwelijk of dat geregistreerd partnerschap". Het openbaar ministerie bij schijn of gebleken dwang
alleen met machtiging van de rechtbank (lid 4). -/
@[artikel "1:51" 1, artikel "1:51" 2, artikel "1:52", artikel "1:53" 1, artikel "1:53" 2, artikel "1:53" 3, artikel "1:53" 4]
def Opposant.magStuiten (g : Stuitingsgrond) (machtigingRechtbank : Bool) : Opposant → Bool
  | .bloedverwant v van => (v.rechteLijn || v.broerOfZus) && magNaaste van
  | .curator van => magNaaste van
  | .huidigePartner band => g == .beletsel band.beletsel
  | .openbaarMinisterie => match g with
    | .beletsel b => b.omMoetStuiten
    | .geenVrijeToestemming dwangGebleken => dwangGebleken && machtigingRechtbank
    | .schijnhuwelijk => machtigingRechtbank
    | .ongeluk _ _ => false
  | .ander => false
where
  magNaaste (van : Huwelijkspartij) : Bool := match g with
    | .beletsel _ => true
    | .ongeluk getroffen andereOnderCuratele => getroffen == van && andereOnderCuratele
    | _ => false

/-- **Een moeder die weet dat haar dochter wordt gedwongen, kan het huwelijk niet zelf stuiten.** Dwang is een stuitingsgrond (art. 1:50), maar art. 1:51 geeft familie de
bevoegdheid alleen bij een beletsel of dreigend ongeluk; alleen het openbaar ministerie kan het, met machtiging en als de dwang genoegzaam is gebleken. -/
theorem art1_51_dwang (o : Opposant) (m d : Bool) (h : o.magStuiten (.geenVrijeToestemming d) m = true) : o = .openbaarMinisterie ∧ m = true ∧ d = true := by
  cases o <;> simp_all [Opposant.magStuiten, Opposant.magStuiten.magNaaste]

/-- **De curator van wie onder curatele staat, kan niet stuiten omdat het huwelijk de ander ongelukkig maakt**; dat kunnen alleen de naaste familie en de curator van die ander. Staat de
wederpartij niet onder curatele, dan kan niemand het. -/
theorem art1_51_lid2_wie (v : Verwantschap) (getroffen van : Huwelijkspartij) (m : Bool) (o : Opposant) :
    ((Opposant.curator van).magStuiten (.ongeluk getroffen true) m = true ↔ getroffen = van) ∧
      ((Opposant.bloedverwant v van).magStuiten (.ongeluk getroffen true) m = true ↔ (v.rechteLijn = true ∨ v.broerOfZus = true) ∧ getroffen = van) ∧
      o.magStuiten (.ongeluk getroffen false) m = false := by
  refine ⟨by simp [Opposant.magStuiten, Opposant.magStuiten.magNaaste], by simp [Opposant.magStuiten, Opposant.magStuiten.magNaaste], ?_⟩
  cases o <;> simp [Opposant.magStuiten, Opposant.magStuiten.magNaaste]

/-- **Een echtgenoot kan alleen wegens zijn eigen huwelijk stuiten**, niet omdat de ander een geregistreerd partnerschap met een derde heeft. -/
theorem art1_52_eigenBand (band : Bandsoort) (b : Huwelijksbeletsel) (m : Bool) : (Opposant.huidigePartner band).magStuiten (.beletsel b) m = true ↔ b = band.beletsel := by
  simp [Opposant.magStuiten]

/-- Art. 1:55: hoe een stuiting verdwijnt. De tekst zegt niet wie de akte laat betekenen of de verklaring aflegt; bedoeld is de opposant. -/
@[artikel "1:55"]
inductive Opheffing where
  /-- a: "op dezelfde wijze als waarop zij is geschied": een akte, betekend aan de ambtenaar van deze gemeente. -/
  | betekendeAkte (gemeente : String)
  /-- b: tegenover de ambtenaar van deze gemeente. -/
  | verklaringBijAmbtenaar (gemeente : String) (inPersoon : Bool)
  /-- c. -/
  | verklaringBijNotaris
  /-- d: een beschikking. -/
  | beschikking (opVerzoekBelanghebbende krachtVanGewijsde : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:55: heft zij de stuiting op? Onder a en b gaat het om "de ambtenaar van de burgerlijke stand, genoemd in het vorige artikel": die van de gemeente waar het huwelijk zal worden voltrokken
(art. 1:54 lid 1). -/
@[artikel "1:55"]
def Opheffing.geldig (huwelijksgemeente : String) : Opheffing → Bool
  | .betekendeAkte g => g == huwelijksgemeente
  | .verklaringBijAmbtenaar g inPersoon => g == huwelijksgemeente && inPersoon
  | .verklaringBijNotaris => true
  | .beschikking verzocht gewijsde => verzocht && gewijsde

/-- Een stuiting: een akte die de opposant laat betekenen. -/
@[artikel "1:54" 1, artikel "1:54" 2, artikel "1:54" 3]
structure Huwelijksstuiting where
  opposant : Opposant
  grond : Stuitingsgrond
  machtigingRechtbank : Bool := false
  /-- Lid 1: de gemeente "waar het huwelijk zal worden voltrokken", zoals die bij de stuiting was aangewezen. Gekozen lezing: wijst het paar later een andere gemeente aan, dan blijft de stuiting
  geldig en houdt zij het huwelijk ook daar tegen. Andere lezing: er moet dan opnieuw worden gestuit. -/
  huwelijksgemeente : String
  /-- Lid 1: betekend aan de ambtenaar van de burgerlijke stand van deze gemeente. -/
  betekendIn : Option String
  /-- Lid 2: de akte kiest woonplaats in deze gemeente. -/
  woonplaatsGekozenIn : Option String
  grondenVermeld : Bool := true
  hoedanigheidVermeld : Bool := true
  /-- Lid 3: het afschrift is onverwijld betekend aan de partij tegen wie de stuiting is gericht. -/
  afschriftAanPartij : Bool := true
  /-- Wat er tot nu toe is gedaan om haar op te heffen. -/
  opheffingen : List Opheffing := []
  deriving DecidableEq, Repr

/-- Wat er aan een stuiting kan schorten. -/
@[artikel "1:54" 1, artikel "1:54" 2, artikel "1:54" 3]
inductive Stuitingsgebrek where
  | nietBetekend
  | geenWoonplaatsGekozen
  | geenGronden
  /-- De akte vermeldt geen hoedanigheid "die aan de opposant de bevoegdheid geeft om het huwelijk te stuiten". -/
  | geenHoedanigheid
  | geenAfschriftAanPartij
  deriving DecidableEq, Repr

/-- Art. 1:54: de gebreken van deze stuiting. Gekozen lezing: wie volgens art. 1:51–1:53 niet mag stuiten, kan ook geen hoedanigheid vermelden die hem de bevoegdheid geeft. Andere lezing: zijn
stuiting houdt het huwelijk tegen tot zij is opgeheven. -/
@[artikel "1:54" 1, artikel "1:54" 2, artikel "1:54" 3]
def Huwelijksstuiting.gebreken (s : Huwelijksstuiting) : List Stuitingsgebrek :=
  (if s.betekendIn == some s.huwelijksgemeente then [] else [.nietBetekend]) ++ (if s.woonplaatsGekozenIn == some s.huwelijksgemeente then [] else [.geenWoonplaatsGekozen]) ++
    (if s.grondenVermeld then [] else [.geenGronden]) ++
    (if s.hoedanigheidVermeld && s.opposant.magStuiten s.grond s.machtigingRechtbank then [] else [.geenHoedanigheid]) ++
    (if s.afschriftAanPartij then [] else [.geenAfschriftAanPartij])

/-- Art. 1:54 lid 2: "alles op straffe van nietigheid". Lid 3, het afschrift, staat daar buiten: de opposant moet het laten betekenen, maar zonder afschrift blijft de stuiting staan. -/
@[artikel "1:54" 2, artikel "1:54" 3]
def Stuitingsgebrek.fataal : Stuitingsgebrek → Bool
  | .geenAfschriftAanPartij => false
  | _ => true

/-- Art. 1:54: is de stuiting geldig gedaan? -/
@[artikel "1:54" 1, artikel "1:54" 2]
def Huwelijksstuiting.geldig (s : Huwelijksstuiting) : Bool := !s.gebreken.any (·.fataal)

/-- Art. 1:54–1:56: staat de stuiting nog open? Zij is geldig gedaan en niet opgeheven. -/
@[artikel "1:54", artikel "1:55", artikel "1:56"]
def Huwelijksstuiting.staatOpen (s : Huwelijksstuiting) : Bool := s.geldig && !s.opheffingen.any (·.geldig s.huwelijksgemeente)

/-- **Het afschrift aan de partij is verplicht, maar de stuiting staat of valt er niet mee.** -/
theorem art1_54_lid3_afschrift (s : Huwelijksstuiting) :
    .geenAfschriftAanPartij ∈ { s with afschriftAanPartij := false }.gebreken ∧ { s with afschriftAanPartij := false }.staatOpen = { s with afschriftAanPartij := true }.staatOpen := by
  constructor
  · simp [Huwelijksstuiting.gebreken]
  · simp [Huwelijksstuiting.staatOpen, Huwelijksstuiting.geldig, Huwelijksstuiting.gebreken, Stuitingsgebrek.fataal]

/-- **Een vader stuit het huwelijk van zijn minderjarige dochter in Zwolle.** Betekent hij de akte in Assen, kiest hij daar woonplaats of noemt hij geen gronden, dan is de stuiting nietig.
Intrekken kan in persoon in Zwolle of bij een notaris, niet bij de ambtenaar in Assen; een beschikking helpt pas als er geen beroep meer openstaat. -/
theorem art1_54_55_inZwolle :
    let s : Huwelijksstuiting := { opposant := .bloedverwant ⟨0, 1⟩ .een, grond := .beletsel .leeftijd, huwelijksgemeente := "Zwolle", betekendIn := some "Zwolle", woonplaatsGekozenIn := some "Zwolle" }
    let na (o : Opheffing) := { s with opheffingen := [o] }.staatOpen
    s.staatOpen = true ∧ { s with betekendIn := some "Assen" }.staatOpen = false ∧ { s with woonplaatsGekozenIn := some "Assen" }.staatOpen = false ∧
      { s with grondenVermeld := false }.staatOpen = false ∧ { s with hoedanigheidVermeld := false }.staatOpen = false ∧ { s with opposant := .ander }.staatOpen = false ∧
      na (.betekendeAkte "Zwolle") = false ∧ na (.betekendeAkte "Assen") = true ∧ na (.verklaringBijAmbtenaar "Zwolle" true) = false ∧ na (.verklaringBijAmbtenaar "Zwolle" false) = true ∧
      na (.verklaringBijAmbtenaar "Assen" true) = true ∧ na .verklaringBijNotaris = false ∧ na (.beschikking true true) = false ∧ na (.beschikking true false) = true ∧
      na (.beschikking false true) = true := by decide +kernel

/-- Een geding tot opheffing van een stuiting, als het huwelijk intussen toch is voltrokken. -/
@[artikel "1:56"]
structure Opheffingsgeding where
  /-- De stuiting zoals zij was bij de voltrekking. -/
  stuiting : Huwelijksstuiting
  /-- Het geding liep nog toen het huwelijk werd voltrokken. -/
  hangendeBijVoltrekking : Bool := true
  /-- Voortgezet "op verlangen van de opposant". -/
  voortgezetDoorOpposant : Bool := true
  /-- De rechter "de gegrondheid der stuiting aanvaardt". -/
  gegrond : Bool := true
  deriving DecidableEq, Repr

/-- Art. 1:56, tweede zin: wordt het huwelijk nietig verklaard? -/
@[artikel "1:56"]
def Opheffingsgeding.nietig (g : Opheffingsgeding) : Bool := g.stuiting.staatOpen && g.hangendeBijVoltrekking && g.voortgezetDoorOpposant && g.gegrond

/-- **Trouwt een meisje van zestien terwijl de rechter nog over de stuiting van haar vader beslist, dan wordt het huwelijk nietig verklaard als hij doorzet en gelijk krijgt.** Zonder een lopend
geding maakt een genegeerde stuiting het huwelijk niet via art. 1:56 nietig, ook niet als zij gegrond was; dan blijft art. 1:69 over. -/
theorem art1_56_hangende :
    let s : Huwelijksstuiting := { opposant := .bloedverwant ⟨0, 1⟩ .een, grond := .beletsel .leeftijd, huwelijksgemeente := "Zwolle", betekendIn := some "Zwolle", woonplaatsGekozenIn := some "Zwolle" }
    let g : Opheffingsgeding := { stuiting := s }
    g.nietig = true ∧ { g with hangendeBijVoltrekking := false }.nietig = false ∧ { g with voortgezetDoorOpposant := false }.nietig = false ∧ { g with gegrond := false }.nietig = false ∧
      { g with stuiting := { s with opheffingen := [.verklaringBijNotaris] } }.nietig = false := by decide +kernel

/-! ## De voltrekking (art. 1:58–1:68) -/

/-- Art. 1:58 lid 1: van wie "de rechtmatigheid van het verblijf in Nederland" vóór de voltrekking opnieuw moet worden nagegaan: "de aanstaande echtgenoot die niet de Nederlandse nationaliteit
bezit". -/
@[artikel "1:58" 1]
def Aktepartner.verblijfOpnieuwNagaan (p : Aktepartner) : Bool := !p.nederlander

/-- Art. 1:58 lid 2: heeft een van beiden geen sterk verblijfsrecht en ziet de ambtenaar een schijnhuwelijk, dan weigert hij de huwelijksakte op te maken "overeenkomstig artikel 18c, tweede lid",
als strijd met de openbare orde. -/
@[artikel "1:58" 2]
def art1_58_weigeringen (een ander : Aktepartner) (op : Dag) (oordeelSchijnhuwelijk : Bool) : List Akteweigering :=
  art1_18c_weigeringen 0 [] [] (!(een.sterk op && ander.sterk op) && oordeelSchijnhuwelijk)

/-- **Twee Nederlanders kan de ambtenaar niet wegens een schijnhuwelijk weigeren, wat hij er ook van denkt.** Weigert hij een paar zonder sterk verblijfsrecht, dan moet dat schriftelijk, met de
weg naar de rechter en een afschrift aan de Immigratie- en Naturalisatiedienst (art. 1:18c lid 3). -/
theorem art1_58_lid2_mededeling (een ander : Aktepartner) (op : Dag) (m : Weigeringsmededeling) (n : een.nederlander = true) (v : m.voldoet [.openbareOrde] = true) :
    (ander.nederlander = true → art1_58_weigeringen een ander op true = []) ∧
      (ander.sterk op = false → art1_58_weigeringen een ander op true = [.openbareOrde] ∧ m.schriftelijk = true ∧ m.noemtVoorziening = true ∧ m.aan.contains .immigratiedienst = true) := by
  constructor
  · intro a; simp [art1_58_weigeringen, art1_18c_weigeringen, Aktepartner.sterk, sterkVerblijfsrecht, n, a]
  · intro a
    refine ⟨by simp [art1_58_weigeringen, art1_18c_weigeringen, a], ?_⟩
    simp [Weigeringsmededeling.voldoet, Akteweigering.mededelingNodig] at v
    simp [v]

/-- **Wie een asielvergunning heeft, heeft hier geen sterk verblijfsrecht**: art. 1:44, 1:25 lid 4 en 1:58 noemen art. 8 onder b, d of e, niet onder c. Wel mag
zijn buitenlandse akte worden ingeschreven (art. 1:25 lid 1: onder c en d). -/
theorem art1_58_asielvergunning :
    let v : Vreemdelingenwet2000.Verblijf := { status := .andere, vergunningen := [{ soort := .asiel, vanaf := 0, tot := some 10 }] }
    sterkVerblijfsrecht false v 5 = false ∧ ({ isOfWasNederlander := false, verblijf := v } : Aktebetrokkene).asielstatus 5 = true := by decide

/-- Waar het huwelijk wordt voltrokken. -/
@[artikel "1:63" 1, artikel "1:64"]
inductive Voltrekkingsplaats where
  /-- Het gemeentehuis van de aangewezen gemeente. -/
  | gemeentehuis
  /-- Art. 1:64: een bijzonder huis. `wettigBeletselBewezen`: een van beiden kan door een "behoorlijk bewezen wettig beletsel" niet naar het gemeentehuis. -/
  | bijzonderHuis (binnenDezelfdeGemeente wettigBeletselBewezen : Bool)
  | elders
  deriving DecidableEq, Repr

/-- Hoe een aanstaande echtgenoot verschijnt. -/
@[artikel "1:65", artikel "1:66"]
inductive Huwelijksverschijning where
  | inPersoon
  /-- Art. 1:66: de minister heeft het "uit hoofde van gewichtige redenen" vergund, de volmacht is een bijzondere, voor dit huwelijk, en zij staat in een authentieke akte. -/
  | gevolmachtigde (vergunningMinister bijzondereVolmacht authentiekeAkte : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:65 en 1:66, ook bij een omzetting (art. 1:80g lid 2): is hij goed verschenen? -/
@[artikel "1:65", artikel "1:66", artikel "1:80g" 2]
def Huwelijksverschijning.inOrde : Huwelijksverschijning → Bool
  | .inPersoon => true
  | .gevolmachtigde vergunning bijzonder authentiek => vergunning && bijzonder && authentiek

/-- Wat een aanstaande echtgenoot tegenover de ambtenaar en de getuigen verklaart. -/
@[artikel "1:67" 1]
structure Jawoord where
  /-- Dat zij "elkander aannemen tot echtgenoten". -/
  neemtAan : Bool := true
  /-- Dat zij "getrouw alle plichten zullen vervullen, die door de wet aan de huwelijkse staat worden verbonden". -/
  zalPlichtenVervullen : Bool := true
  deriving DecidableEq, Repr

/-- Wat de ambtenaar na het jawoord doet. -/
@[artikel "1:67" 2]
inductive Slothandeling where
  /-- Hij verklaart "dat partijen door de echt aan elkander zijn verbonden". -/
  | verbondenVerklaard
  /-- Hij maakt daarvan een akte op in het daartoe bestemde register. -/
  | akteOpgemaakt
  deriving DecidableEq, Repr

/-- De voltrekking zelf. -/
@[artikel "1:63" 1, artikel "1:64", artikel "1:65", artikel "1:66", artikel "1:67" 1, artikel "1:67" 2]
structure Voltrekking where
  openbaar : Bool := true
  plaats : Voltrekkingsplaats := .gemeentehuis
  /-- De gemeente van de ambtenaar van de burgerlijke stand. -/
  ambtenaarVan : String
  /-- Aantal meerderjarige getuigen. -/
  getuigen : Nat
  een : Huwelijksverschijning := .inPersoon
  ander : Huwelijksverschijning := .inPersoon
  /-- Art. 1:63 lid 2: de melding is elektronisch gedaan. -/
  elektronischGemeld : Bool := false
  /-- Het document waarmee ieder "uiterlijk ter gelegenheid van de huwelijksvoltrekking" zijn identiteit aantoonde. -/
  documentEen : Option WetOpDeIdentificatieplicht.Document := none
  documentAnder : Option WetOpDeIdentificatieplicht.Document := none
  jawoordEen : Jawoord := {}
  jawoordAnder : Jawoord := {}
  /-- Wat de ambtenaar "terstond" na het jawoord deed. -/
  daarna : List Slothandeling := [.verbondenVerklaard, .akteOpgemaakt]
  deriving DecidableEq, Repr

/-- Art. 1:63 en 1:64: het aantal getuigen: twee tot en met vier in het gemeentehuis, zes in een bijzonder huis. De tekst zegt "zes", zonder "ten minste"; het model leest precies
zes. -/
@[artikel "1:63" 1, artikel "1:64"]
def Voltrekking.genoegGetuigen (v : Voltrekking) : Bool :=
  match v.plaats with
  | .bijzonderHuis _ _ => v.getuigen == 6
  | _ => decide (2 ≤ v.getuigen) && decide (v.getuigen ≤ 4)

/-- Art. 1:63 lid 1 en 1:64: mag het hier? In het gemeentehuis, of bij een bewezen beletsel in een bijzonder huis "binnen dezelfde gemeente". -/
@[artikel "1:63" 1, artikel "1:64"]
def Voltrekkingsplaats.toegestaan : Voltrekkingsplaats → Bool
  | .gemeentehuis => true
  | .bijzonderHuis binnen beletsel => binnen && beletsel
  | .elders => false

/-- Art. 1:63 lid 2: na een elektronische melding tonen beide aanstaande echtgenoten hun identiteit aan met een document van art. 1 van de Wet op de identificatieplicht. Na een andere melding
vraagt dit lid niets. -/
@[artikel "1:63" 2]
def Voltrekking.identiteitInOrde (v : Voltrekking) : Bool :=
  !v.elektronischGemeld || (v.documentEen.any WetOpDeIdentificatieplicht.art1_identiteitsbewijs && v.documentAnder.any WetOpDeIdentificatieplicht.art1_identiteitsbewijs)

/-- Art. 1:63–1:66: is de vorm in orde? Dit geldt ook voor een geregistreerd partnerschap (art. 1:80a lid 5). `aangewezen`: de gemeente die de aanstaande echtgenoten kozen. Gekozen lezing: ook in
een bijzonder huis is de voltrekking openbaar, want art. 1:64 wijkt alleen af van de plaats en het aantal getuigen. Andere lezing: daar hoeft dat niet. -/
@[artikel "1:63" 1, artikel "1:63" 2, artikel "1:64", artikel "1:65", artikel "1:66"]
def Voltrekking.vormInOrde (v : Voltrekking) (aangewezen : String) : Bool :=
  v.openbaar && v.ambtenaarVan == aangewezen && v.plaats.toegestaan && v.genoegGetuigen && v.een.inOrde && v.ander.inOrde && v.identiteitInOrde

/-- Art. 1:67 lid 1: hebben allebei het hele jawoord gegeven? -/
@[artikel "1:67" 1]
def Voltrekking.jawoord (v : Voltrekking) : Bool :=
  v.jawoordEen.neemtAan && v.jawoordEen.zalPlichtenVervullen && v.jawoordAnder.neemtAan && v.jawoordAnder.zalPlichtenVervullen

/-- Art. 1:67 lid 2: wat de ambtenaar "terstond nadat deze verklaring is afgelegd" moet doen. Zonder jawoord niets. -/
@[artikel "1:67" 2]
def Voltrekking.slothandelingen (v : Voltrekking) : List Slothandeling := if v.jawoord then [.verbondenVerklaard, .akteOpgemaakt] else []

/-- Art. 1:63–1:67: is het huwelijk volgens de regels voltrokken? -/
@[artikel "1:63" 1, artikel "1:63" 2, artikel "1:64", artikel "1:65", artikel "1:66", artikel "1:67" 1, artikel "1:67" 2]
def Voltrekking.volgensRegels (v : Voltrekking) (aangewezen : String) : Bool :=
  v.vormInOrde aangewezen && v.jawoord && v.slothandelingen.all v.daarna.contains

/-- **Geen aantal getuigen past zowel in het gemeentehuis als aan een ziekbed.** -/
theorem art1_64_andereGetuigen (v : Voltrekking) (g b : Bool) :
    ({ v with plaats := .bijzonderHuis g b } : Voltrekking).genoegGetuigen = true → ({ v with plaats := .gemeentehuis } : Voltrekking).genoegGetuigen = false := by
  simp [Voltrekking.genoegGetuigen]; omega

/-- **In het gemeentehuis kan het met twee, drie of vier getuigen, aan een ziekbed alleen met zes.** -/
theorem art1_63_64_aantalGetuigen :
    let kan (p : Voltrekkingsplaats) := (List.range 9).filter fun n => ({ ambtenaarVan := "Zwolle", plaats := p, getuigen := n } : Voltrekking).vormInOrde "Zwolle"
    kan .gemeentehuis = [2, 3, 4] ∧ kan (.bijzonderHuis true true) = [6] := by decide +kernel

/-- **Aan een ziekbed trouwen kan alleen in de eigen gemeente en met een bewezen beletsel; op het strand trouwen kent de wet niet.** -/
theorem art1_63_64_plaats (v : Voltrekking) (g : String) (a b : Bool) :
    { v with plaats := .elders }.vormInOrde g = false ∧ ({ v with plaats := .bijzonderHuis a b }.vormInOrde g = true → a = true ∧ b = true) ∧
      { v with openbaar := false }.vormInOrde g = false := by
  refine ⟨by simp [Voltrekking.vormInOrde, Voltrekkingsplaats.toegestaan], ?_, by simp [Voltrekking.vormInOrde]⟩
  simp only [Voltrekking.vormInOrde, Voltrekkingsplaats.toegestaan, Bool.and_eq_true]
  exact fun h => h.1.1.1.1.2

/-- **Wie aan de balie meldde, hoeft bij de trouwerij geen paspoort te laten zien; wie elektronisch meldde wel, en dan allebei.** Een verlopen paspoort telt niet. -/
theorem art1_63_lid2_beiden :
    let pas (geldig : Bool) : Option WetOpDeIdentificatieplicht.Document := some (.reisdocument .nationaalPaspoort geldig)
    let v : Voltrekking := { ambtenaarVan := "Zwolle", getuigen := 2 }
    v.volgensRegels "Zwolle" = true ∧ { v with elektronischGemeld := true, documentEen := pas true }.volgensRegels "Zwolle" = false ∧
      { v with elektronischGemeld := true, documentAnder := pas true }.volgensRegels "Zwolle" = false ∧
      { v with elektronischGemeld := true, documentEen := pas true, documentAnder := pas false }.volgensRegels "Zwolle" = false ∧
      { v with elektronischGemeld := true, documentEen := pas true, documentAnder := pas true }.volgensRegels "Zwolle" = true ∧ v.volgensRegels "Assen" = false := by decide +kernel

/-- **Een onderhandse of algemene volmacht is niet genoeg om een ander voor je te laten trouwen**, ook niet met vergunning van de minister, en een volmacht zonder vergunning evenmin. -/
theorem art1_66_volmacht (v : Voltrekking) (g : String) (a b c : Bool) (h : { v with een := .gevolmachtigde a b c }.vormInOrde g = true) : a = true ∧ b = true ∧ c = true := by
  simp only [Voltrekking.vormInOrde, Huwelijksverschijning.inOrde, Bool.and_eq_true] at h
  exact ⟨h.1.1.2.1.1, h.1.1.2.1.2, h.1.1.2.2⟩

/-- **Zegt een van beiden geen ja, of belooft hij niet de huwelijkse plichten te vervullen, dan verklaart de ambtenaar hen niet verbonden en maakt hij geen akte op.** Zeggen zij allebei ja, dan is
de voltrekking pas volgens de regels als hij beide doet. -/
theorem art1_67_lid2_naJawoord (v : Voltrekking) (g : String) :
    ((v.slothandelingen = [] ∧ v.volgensRegels g = false) ∨ v.jawoordEen = {} ∧ v.jawoordAnder = {}) ∧
      { v with daarna := [.verbondenVerklaard] }.volgensRegels g = false ∧ { v with daarna := [.akteOpgemaakt] }.volgensRegels g = false := by
  refine ⟨?_, ?_, ?_⟩
  · rcases a : v.jawoordEen with ⟨x, y⟩
    rcases b : v.jawoordAnder with ⟨z, w⟩
    cases x <;> cases y <;> cases z <;> cases w <;> simp [Voltrekking.slothandelingen, Voltrekking.volgensRegels, Voltrekking.jawoord, a, b]
  all_goals cases h : v.jawoord <;> simp_all [Voltrekking.volgensRegels, Voltrekking.slothandelingen, Voltrekking.jawoord]

/-- Wat er tussen de melding en de voltrekking of registratie speelt. -/
@[artikel "1:44" 1, artikel "1:46", artikel "1:56", artikel "1:58" 1, artikel "1:58" 2, artikel "1:62"]
structure Huwelijksdossier where
  /-- De aangewezen gemeente. -/
  gemeente : String
  /-- De dag waarop het voornemen kenbaar is gemaakt (`Meldsituatie.kenbaarOp`); `none`: nog niet. -/
  gemeld : Option Dag
  /-- Art. 1:62 lid 2: vrijstelling van de wachttijd. -/
  vrijstelling : Bool := false
  stuitingen : List Huwelijksstuiting := []
  partnerEen : Aktepartner := ⟨true, { status := .andere }⟩
  partnerAnder : Aktepartner := ⟨true, { status := .andere }⟩
  /-- Art. 1:44 lid 1 onder b: de laatste dag waarop de ambtenaar een rechterlijke toestemming "bij de betrokken griffie" heeft nagegaan. -/
  griffieGeraadpleegdOp : Option Dag := none
  /-- Art. 1:58 lid 1: de ambtenaar heeft het verblijfsrecht opnieuw nagegaan. -/
  verblijfOpnieuwNagegaan : Bool := false
  /-- Art. 1:58 lid 2: hij ziet een schijnhuwelijk. -/
  oordeelSchijnhuwelijk : Bool := false
  deriving Repr

/-- Art. 1:44 lid 1 onder b, 1:46, 1:56, 1:58 en 1:62: staat er op de trouwdag niets in de weg? Geen openstaande stuiting, binnen de termijnen, een rechterlijke toestemming en het verblijfsrecht zijn zo nodig nagegaan en er is geen weigering.
Gekozen lezing: de ambtenaar moet de toestemming bij de griffie hebben nagegaan voordat hij het huwelijk voltrekt, al noemt art. 1:44 geen moment. Andere lezing: laat hij het na, dan houdt dat de voltrekking niet tegen.
Dit geldt ook voor een geregistreerd partnerschap (art. 1:80a lid 4 en 5). -/
@[artikel "1:44" 1, artikel "1:46", artikel "1:56", artikel "1:58" 1, artikel "1:58" 2, artikel "1:62"]
def Huwelijksdossier.vrij (d : Huwelijksdossier) (h : Huwelijksvoornemen) : Bool :=
  !d.stuitingen.any (·.staatOpen) && d.gemeld.any (binnenHuwelijksvenster · h.op.nr d.vrijstelling) && h.griffieInOrde d.griffieGeraadpleegdOp &&
    (!(d.partnerEen.verblijfOpnieuwNagaan || d.partnerAnder.verblijfOpnieuwNagaan) || d.verblijfOpnieuwNagegaan) &&
    (art1_58_weigeringen d.partnerEen d.partnerAnder h.op.nr d.oordeelSchijnhuwelijk).isEmpty

/-- Mag er nu getrouwd worden? Geen beletsel, en niets in het dossier staat in de weg. -/
@[artikel "1:56", artikel "1:57"]
def magVoltrekken (h : Huwelijksvoornemen) (d : Huwelijksdossier) : Bool := h.magTrouwen && d.vrij h

/-- **Zolang één stuiting openstaat, mag het huwelijk niet worden voltrokken** (art. 1:56); een nietige of opgeheven stuiting houdt niets tegen. -/
theorem art1_56_stuitingTelt (h : Huwelijksvoornemen) (d : Huwelijksdossier) (s : Huwelijksstuiting) :
    magVoltrekken h { d with stuitingen := s :: d.stuitingen } = (!s.staatOpen && magVoltrekken h d) := by
  cases c : s.staatOpen <;> simp [magVoltrekken, Huwelijksdossier.vrij, c]

/-- **Gaf de kantonrechter toestemming voor een huwelijk van iemand onder curatele, dan trouwt de ambtenaar het paar niet voordat hij dat bij de griffie heeft nagevraagd.** Het paar hoeft daar niet op te wachten: de wachttijd loopt vanaf de melding, dus belt de ambtenaar
op de trouwdag zelf, dan is dat op tijd; een dag later niet. Een vraag van voor de beschikking telt niet, en hebben zij allebei een beschikking nodig, dan ook niet een van
voor de laatste. Gaf bij drank- of drugsmisbruik de curator toestemming, zoals nadat het gerechtshof die van de kantonrechter vernietigde, of is de curatele intussen opgeheven, dan hoeft hij niets na te vragen; bij een curatele wegens
de lichamelijke of geestelijke toestand telt de toestemming van de curator niet (art. 1:38). -/
theorem art1_44_griffie (h : Huwelijksvoornemen) (d : Huwelijksdossier) (a : Aanstaande) (ha : a = h.een ∨ a = h.ander)
    (c : a.curatele.isSome = true) (n : a.toestemmingCurator = false ∨ a.curatele = some .toestand) (k : a.toestemmingKantonrechter.isSome = true) :
    magVoltrekken h { d with griffieGeraadpleegdOp := none } = false ∧
      (let een : Aanstaande := { geboren := ⟨1990, 1, 1⟩, curatele := some .toestand, toestemmingKantonrechter := some { beschikking := Datum.nr ⟨2023, 12, 1⟩ } }
       let paar : Huwelijksvoornemen := { een := een, ander := { geboren := ⟨1991, 1, 1⟩ }, op := ⟨2024, 2, 23⟩ }
       let melding : Option Dag := ({ voornemen := paar, op := Datum.nr ⟨2024, 2, 9⟩ } : Meldsituatie).kenbaarOp { gegevens := Huwelijksgegeven.alle }
       let dossier : Huwelijksdossier := { gemeente := "Zwolle", gemeld := melding, griffieGeraadpleegdOp := some paar.op.nr }
       magVoltrekken paar dossier = true ∧ magVoltrekken paar { dossier with griffieGeraadpleegdOp := some (paar.op.nr + 1) } = false ∧ magVoltrekken paar { dossier with griffieGeraadpleegdOp := none } = false ∧
         [(⟨2023, 11, 30⟩ : Datum), ⟨2023, 12, 1⟩].map (fun op => magVoltrekken paar { dossier with griffieGeraadpleegdOp := some op.nr }) = [false, true] ∧
         (let later : Aanstaande := { een with toestemmingKantonrechter := some { beschikking := Datum.nr ⟨2024, 1, 5⟩ } }
          [(⟨2024, 1, 4⟩ : Datum), ⟨2024, 1, 5⟩].map (fun op => ({ paar with ander := later } : Huwelijksvoornemen).griffieInOrde (some op.nr)) = [false, true]) ∧
         magVoltrekken { paar with een := { een with curatele := none } } { dossier with griffieGeraadpleegdOp := none } = true) ∧
      (let een : Aanstaande := { geboren := ⟨1990, 1, 1⟩, curatele := some .drankOfDrugs, toestemmingCurator := true, toestemmingKantonrechter := some { beschikking := Datum.nr ⟨2023, 12, 1⟩, vernietigdOp := some (Datum.nr ⟨2024, 1, 10⟩) } }
       magVoltrekken { een := een, ander := { geboren := ⟨1991, 1, 1⟩ }, op := ⟨2024, 2, 23⟩ } { gemeente := "Zwolle", gemeld := some (Datum.nr ⟨2024, 2, 9⟩) } = true) := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  obtain ⟨t, k⟩ := Option.isSome_iff_exists.1 k
  have v : a.teVerifierenToestemming = some t := by rcases n with n | n <;> cases z : a.curatele <;> simp_all [Aanstaande.teVerifierenToestemming]
  have g : h.griffieInOrde none = false := by rcases ha with rfl | rfl <;> simp [Huwelijksvoornemen.griffieInOrde, v]
  simp [magVoltrekken, Huwelijksdossier.vrij, g]

/-- **Uitwijken naar een andere gemeente helpt niet tegen een stuiting**: is in Zwolle geldig gestuit, dan mag het paar ook in Assen niet trouwen. -/
theorem art1_56_andereGemeente (h : Huwelijksvoornemen) (d : Huwelijksdossier) (s : Huwelijksstuiting) (m : s ∈ d.stuitingen) (o : s.staatOpen = true) (g : String) :
    magVoltrekken h { d with gemeente := g } = false := by
  have a : d.stuitingen.any (·.staatOpen) = true := List.any_eq_true.2 ⟨s, m, o⟩
  simp [magVoltrekken, Huwelijksdossier.vrij, a]

/-- **Met vrijstelling van het openbaar ministerie kan een paar op de dag van de melding trouwen** (art. 1:62 lid 2), zonder pas veertien dagen later. Zonder melding kan het nooit. -/
theorem art1_62_lid2_vrijstelling :
    let h (op : Datum) : Huwelijksvoornemen := { een := { geboren := ⟨1990, 1, 1⟩ }, ander := { geboren := ⟨1991, 1, 1⟩ }, op := op }
    let d : Huwelijksdossier := { gemeente := "Zwolle", gemeld := some (Datum.nr ⟨2024, 2, 9⟩) }
    magVoltrekken (h ⟨2024, 2, 9⟩) { d with vrijstelling := true } = true ∧ magVoltrekken (h ⟨2024, 2, 9⟩) d = false ∧ magVoltrekken (h ⟨2024, 2, 23⟩) d = true ∧
      magVoltrekken (h ⟨2025, 2, 9⟩) { d with vrijstelling := true } = false ∧ magVoltrekken (h ⟨2024, 2, 23⟩) { d with gemeld := none, vrijstelling := true } = false := by decide +kernel

/-- **Trouwt een Nederlander met iemand die hier alleen op een visum is, dan kijkt de ambtenaar eerst opnieuw naar het verblijfsrecht** (art. 1:58 lid 1). Bij twee Nederlanders hoeft dat niet en
telt ook een vermoeden van schijn niet. -/
theorem art1_58_lid1_opnieuw :
    let h : Huwelijksvoornemen := { een := { geboren := ⟨1990, 1, 1⟩ }, ander := { geboren := ⟨1991, 1, 1⟩ }, op := ⟨2024, 3, 9⟩ }
    let d : Huwelijksdossier := { gemeente := "Zwolle", gemeld := some (Datum.nr ⟨2024, 2, 9⟩) }
    let visum : Aktepartner := ⟨false, { status := .andere }⟩
    magVoltrekken h d = true ∧ magVoltrekken h { d with oordeelSchijnhuwelijk := true } = true ∧ magVoltrekken h { d with partnerAnder := visum } = false ∧
      magVoltrekken h { d with partnerAnder := visum, verblijfOpnieuwNagegaan := true } = true ∧
      magVoltrekken h { d with partnerAnder := visum, verblijfOpnieuwNagegaan := true, oordeelSchijnhuwelijk := true } = false := by decide +kernel

/-- Art. 1:68 lid 1: een godsdienstige plechtigheid mag pas als de partijen de bedienaar hebben laten zien dat het huwelijk "ten overstaan van de ambtenaar van de burgerlijke stand is voltrokken". `aangetoond`: de huwelijken die
zij laten zien. -/
@[artikel "1:68" 1]
def art1_68_plechtigheidMag (aangetoond : List Huwelijksvorm) : Bool := aangetoond.any (·.teltVoorDeWet)

/-- **Eerst naar het gemeentehuis, dan naar de kerk**: een bewijs van een andere religieuze plechtigheid is niet genoeg. -/
theorem art1_68_lid1_eerstBurgerlijk : art1_68_plechtigheidMag [] = false ∧ art1_68_plechtigheidMag [.alleenReligieus] = false ∧ art1_68_plechtigheidMag [.burgerlijk] = true := by decide

/-- Een verzoek om mee te werken aan het einde van een religieuze of levensbeschouwelijke verbintenis. -/
@[artikel "1:68" 2]
structure Religieusverzoek where
  /-- Degene van wie medewerking wordt gevraagd, is partij bij de verbintenis. -/
  isPartij : Bool := true
  /-- "indien een andere partij daarom verzoekt". -/
  verzoekVanAnderePartij : Bool := true
  zwaarwegendeBelangen : Bool := false
  /-- Medewerking kan "in redelijkheid niet [...] worden gevergd". -/
  nietTeVergen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:68 lid 2: moet hij meewerken aan het teniet doen gaan van de verbintenis? Alleen niet als dat "gelet op zwaarwegende belangen in redelijkheid niet kan worden gevergd". -/
@[artikel "1:68" 2]
def Religieusverzoek.meewerken (r : Religieusverzoek) : Bool := r.isPartij && r.verzoekVanAnderePartij && !(r.zwaarwegendeBelangen && r.nietTeVergen)

/-- **Een man moet meewerken aan de religieuze scheiding van zijn vrouw**; een zwaarwegend belang alleen is niet genoeg om te weigeren, en een buitenstaander kan het niet vragen. -/
theorem art1_68_lid2_weigeren (r : Religieusverzoek) (p : r.isPartij = true) (v : r.verzoekVanAnderePartij = true) :
    (r.meewerken = false ↔ r.zwaarwegendeBelangen = true ∧ r.nietTeVergen = true) ∧ { r with verzoekVanAnderePartij := false }.meewerken = false ∧ { r with isPartij := false }.meewerken = false := by
  simp [Religieusverzoek.meewerken, p, v]

end Wetgeving.BurgerlijkWetboek
