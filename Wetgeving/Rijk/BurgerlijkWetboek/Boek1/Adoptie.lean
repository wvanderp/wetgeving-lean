import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Afstamming
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Artikelnummer

/-!
# Burgerlijk Wetboek Boek 1, titel 12: adoptie (art. 1:227–1:232)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

`Adoptieverzoek.belemmeringen` geeft alles wat aan toewijzing in de weg staat. Het belang van het kind en de vraag of het nog iets van zijn ouders te
verwachten heeft, zijn oordelen van de rechter en komen als invoer binnen. Het gezag en de omgang na een adoptie (art. 1:229 lid 4 en 5) staan in `Adoptiegevolgen.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Welk gezag een ouder over het kind heeft. -/
@[artikel "1:228" 1]
inductive Oudergezag where
  | geen
  | alleen
  /-- Samen met zijn echtgenoot, geregistreerde partner of andere levensgezel die het kind adopteert. -/
  | metAdoptant
  /-- Samen met een ander, zoals de andere ouder. -/
  | metAnder
  deriving DecidableEq, Repr

/-- Een ouder van het kind, en wat hij tegen de adoptie inbrengt. -/
@[artikel "1:228" 1, artikel "1:228" 2]
structure Ouderstandpunt where
  spreektTegen : Bool
  /-- De adoptant is de echtgenoot, geregistreerde partner of andere levensgezel van deze ouder. Zijn band met het kind blijft (art. 1:229 lid 3). -/
  partnerVanAdoptant : Bool := false
  gezag : Oudergezag := .geen
  /-- Lid 2 onder a. -/
  nauwelijksSamengeleefd : Bool := false
  /-- Lid 2 onder b. -/
  gezagMisbruiktOfVerwaarloosd : Bool := false
  /-- Lid 2 onder c: artikelen van het Wetboek van Strafrecht waarvoor hij onherroepelijk is veroordeeld, gepleegd tegen het kind. -/
  veroordeeldWegens : List WetboekVanStrafrecht.Artikelnr := []
  /-- De rechter gaat aan de tegenspraak voorbij; dat "kan" hij in de gevallen van lid 2, en het hoeft niet. -/
  rechterGaatVoorbij : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:228 lid 2 onder c: de titels XIII tot en met XV en XVIII tot en met XX van Boek 2 van het Wetboek van Strafrecht. -/
@[artikel "1:228" 2]
def art1_228_lid2_titels : List WetboekVanStrafrecht.TitelBoek2 := [.XIII, .XIV, .XV, .XVIII, .XIX, .XIXA, .XX]

@[artikel "1:228" 2]
def art1_228_lid2_misdrijf (a : WetboekVanStrafrecht.Artikelnr) : Bool := art1_228_lid2_titels.any (·.artikelen.bevat a)

open WetboekVanStrafrecht.Notatie in
/-- **Een ouder die het kind door schuld zwaar verwondt, houdt zijn stem; een ouder die het mishandelt niet.** Opzetverkrachting (243), mishandeling (300) en verlating (255) staan in de lijst, zwaar letsel
door schuld (308, titel XXI) en diefstal (310) niet. -/
theorem art1_228_lid2_grens :
    ([sr!"243", sr!"255", sr!"285", sr!"287", sr!"300"].all art1_228_lid2_misdrijf) = true ∧ ([sr!"308", sr!"310"].any art1_228_lid2_misdrijf) = false := by decide

/-- Lid 2: de rechter kan aan de tegenspraak voorbijgaan. -/
@[artikel "1:228" 2]
def Ouderstandpunt.magGepasseerd (o : Ouderstandpunt) : Bool :=
  o.nauwelijksSamengeleefd || o.gezagMisbruiktOfVerwaarloosd || o.veroordeeldWegens.any art1_228_lid2_misdrijf

open WetboekVanStrafrecht.Notatie in
/-- **Elke grond van lid 2 volstaat op zichzelf, en zonder grond kan de rechter niet aan de tegenspraak voorbij.** Een veroordeling voor diefstal (310) is er geen; naast een veroordeling voor
mishandeling (300) doet zij niet af aan die grond. -/
theorem art1_228_lid2_gronden (t : Bool) :
    let o : Ouderstandpunt := { spreektTegen := t }
    o.magGepasseerd = false ∧ { o with nauwelijksSamengeleefd := true }.magGepasseerd = true ∧ { o with gezagMisbruiktOfVerwaarloosd := true }.magGepasseerd = true ∧
      { o with veroordeeldWegens := [sr!"310"] }.magGepasseerd = false ∧ { o with veroordeeldWegens := [sr!"310", sr!"300"] }.magGepasseerd = true := by cases t <;> decide

/-- Art. 1:228 lid 1 onder d en lid 2: houdt deze ouder de adoptie tegen? Alleen niet als de rechter aan zijn tegenspraak voorbij mag gaan én dat doet. -/
@[artikel "1:228" 1, artikel "1:228" 2]
def Ouderstandpunt.houdtTegen (o : Ouderstandpunt) : Bool := o.spreektTegen && !(o.magGepasseerd && o.rechterGaatVoorbij)

/-- Wie adopteert. -/
@[artikel "1:227" 1, artikel "1:227" 2]
inductive Adoptievorm where
  | alleen
  | samen
  /-- Echtgenoot, geregistreerde partner of andere levensgezel van een ouder. -/
  | partnerVanOuder
  deriving DecidableEq, Repr

/-- Art. 1:227 lid 1: "op verzoek van twee personen tezamen of op verzoek van één persoon alleen". Ook de partner van een ouder verzoekt alleen (lid 2, tweede zin). -/
@[artikel "1:227" 1, artikel "1:227" 2]
def Adoptievorm.aantal : Adoptievorm → Nat
  | .samen => 2
  | .alleen | .partnerVanOuder => 1

/-- Art. 1:228 lid 1 onder g: heeft deze ouder het gezag dat de adoptie toelaat? De ouders hebben "niet of niet langer het gezag". Adopteert de partner van een ouder, dan heeft juist "deze ouder alleen of samen met" die partner
het gezag, en de andere ouder niet. -/
@[artikel "1:228" 1]
def Ouderstandpunt.gezagLaatToe (o : Ouderstandpunt) (vorm : Adoptievorm) : Bool :=
  if vorm == .partnerVanOuder && o.partnerVanAdoptant then o.gezag == .alleen || o.gezag == .metAdoptant else o.gezag == .geen

/-- Een adoptant. -/
structure Adoptant where
  geboren : Datum
  /-- Het kind is zijn kleinkind. -/
  grootouder : Bool := false
  deriving DecidableEq, Repr

/-- Een verzoek tot adoptie. -/
@[artikel "1:227" 1, artikel "1:227" 2, artikel "1:227" 3, artikel "1:227" 4, artikel "1:228" 1, artikel "1:228" 3]
structure Adoptieverzoek where
  vorm : Adoptievorm
  adoptanten : List Adoptant
  /-- Alle verwantschappen tussen twee adoptanten onderling. -/
  onderlingVerwant : List Huwelijksverwantschap := []
  /-- Ontheffing van de minister van het verbod van art. 1:41 (lid 2 van dat artikel). -/
  ontheffing : Bool := false
  verzoek : Datum
  /-- De dag van het eerste verzoek tot adoptie van dit kind, als dit een later verzoek is. -/
  eersteVerzoek : Datum := verzoek
  /-- De dag van de uitspraak. -/
  uitspraak : Datum := verzoek
  kindGeboren : Datum
  /-- Het kind is op deze dag met toepassing van art. 1:253ha meerderjarig verklaard. -/
  kindMeerderjarigVerklaard : Option Datum := none
  /-- Onafgebroken samenleving, met elkaar of met de ouder, sinds deze dag. -/
  samenlevingSinds : Option Datum := none
  /-- Verzorging en opvoeding door de adoptant(en) sinds deze dag; bij de partner van een ouder "vanaf het moment van feitelijk gezamenlijk verzorgen en opvoeden" met die ouder. -/
  verzorgingSinds : Option Datum := none
  /-- Het aantal dagen sindsdien waarop hij of zij het kind niet verzorgden. -/
  verzorgingOnderbroken : Nat := 0
  /-- Het kind is of wordt geboren binnen de relatie van de adoptant en de ouder. Of die relatie nog bestaat, vragen art. 1:227 lid 4 en 1:228 lid 3 niet. -/
  geborenBinnenRelatie : Bool := false
  /-- Die relatie is er een "van de moeder met een levensgezel van gelijk geslacht" (art. 1:228 lid 3). -/
  gelijkGeslacht : Bool := false
  /-- Het kind is verwekt "door en ten gevolge van" deze donorbevruchting (art. 1:227 lid 4). -/
  donorbevruchting : Option Donorbevruchting := none
  /-- De dag waarop de adoptant het kind zelf heeft verwekt, of instemde met "een daad die de verwekking van het kind met eigen zaad tot gevolg heeft gehad" (art. 1:28c lid 3). -/
  verwektMetEigenZaad : Option Dag := none
  /-- De dag vanaf wanneer de wijziging van het geslacht van de adoptant werkt (art. 1:28c lid 1). -/
  geslachtGewijzigd : Option Dag := none
  bezwaarKind : Bool := false
  /-- Een kind onder de twaalf dat zijn belangen redelijk kan waarderen. -/
  jongKindOordeelt : Bool := false
  /-- Alle ouders die het kind heeft, ook de ouder wiens partner adopteert. -/
  ouders : List Ouderstandpunt := []
  /-- Geboortedatum van de moeder. -/
  moederGeboren : Option Datum := none
  kennelijkBelang : Bool
  /-- Lid 3: het kind heeft van zijn ouder of ouders als ouder niets meer te verwachten. -/
  nietsMeerTeVerwachten : Bool
  /-- Lid 4: de adoptie is kennelijk niet in het belang van het kind. -/
  kennelijkNietInBelang : Bool := false
  deriving DecidableEq, Repr

/-- Wat aan toewijzing in de weg staat. -/
@[artikel "1:227", artikel "1:228" 1]
inductive Adoptiebelemmering where
  | aantalAdoptanten
  | adoptantenMogenNietTrouwen
  | tekortSamengeleefd
  | belang
  | kindMeerderjarig
  | bezwaarKind
  | kleinkind
  | leeftijdsverschil
  | tegenspraak
  | moederJongerDanZestien
  | tekortVerzorgd
  | gezag
  deriving DecidableEq, Repr

/-- Art. 1:228 lid 1 onder a: het kind is "op de dag van het eerste verzoek" minderjarig (art. 1:233), ook als het bij een later verzoek al achttien is. -/
@[artikel "1:228" 1]
def Adoptieverzoek.kindMinderjarig (a : Adoptieverzoek) : Bool :=
  art1_233_minderjarig a.kindGeboren a.eersteVerzoek (a.kindMeerderjarigVerklaard.any fun d => decide (d.nr ≤ a.eersteVerzoek.nr))

/-- Art. 1:228 lid 1 onder f: "gedurende ten minste een jaar" verzorgd en opgevoed. Onderbrekingen tellen niet mee, maar het jaar hoeft niet aaneengesloten te zijn. Gekozen lezing: het jaar moet op de dag van de uitspraak vol
zijn, want onder a en e staat "op de dag van het verzoek" en hier niet. Andere lezing: op de dag van het verzoek. -/
@[artikel "1:228" 1]
def Adoptieverzoek.jaarVerzorgd (a : Adoptieverzoek) : Bool := a.verzorgingSinds.any fun d => decide (Kalender.jarenLater (d.nr + a.verzorgingOnderbroken) 1 ≤ a.uitspraak.nr)

/-- Art. 1:228 lid 1: de voorwaarden a tot en met g waaraan niet is voldaan. Lid 3: het jaar van verzorging geldt niet voor een kind geboren binnen een relatie van
de moeder met een andere vrouw. -/
@[artikel "1:228" 1, artikel "1:228" 2, artikel "1:228" 3]
def Adoptieverzoek.voorwaarden (a : Adoptieverzoek) : List Adoptiebelemmering :=
  (if a.kindMinderjarig then [] else [.kindMeerderjarig]) ++
  (if a.bezwaarKind && (a.kindGeboren.leeftijdBereikt a.verzoek 12 || a.jongKindOordeelt) then [.bezwaarKind] else []) ++
  (if a.adoptanten.any (·.grootouder) then [.kleinkind] else []) ++
  (if a.adoptanten.all (·.geboren.leeftijdBereikt a.kindGeboren 18) then [] else [.leeftijdsverschil]) ++
  (if a.ouders.any (·.houdtTegen) then [.tegenspraak] else []) ++
  (if a.moederGeboren.any (!·.leeftijdBereikt a.verzoek 16) then [.moederJongerDanZestien] else []) ++
  (if a.jaarVerzorgd || (a.geborenBinnenRelatie && a.gelijkGeslacht) then [] else [.tekortVerzorgd]) ++
  (if a.ouders.all (·.gezagLaatToe a.vorm) && (a.vorm != .partnerVanOuder || a.ouders.any (·.partnerVanAdoptant)) then [] else [.gezag])

/-- Art. 1:227 lid 2: drie jaar samenleven. Voor de partner van de ouder vervalt dat als het kind binnen de relatie is geboren. -/
@[artikel "1:227" 2]
def Adoptieverzoek.genoegSamengeleefd (a : Adoptieverzoek) : Bool :=
  let drieJaar := a.samenlevingSinds.any (·.leeftijdBereikt a.verzoek 3)
  match a.vorm with
  | .alleen => true
  | .samen => drieJaar
  | .partnerVanOuder => drieJaar || a.geborenBinnenRelatie

/-- Art. 1:28c lid 3, tweede zin: de adoptant heeft het kind "na de wijziging van de vermelding van het geslacht" zelf verwekt, of toen met zo'n verwekking ingestemd. De wijziging werkt vanaf haar
dag (lid 1), dus die dag telt mee. -/
@[artikel "1:28c" 3]
def Adoptieverzoek.verwekkerNaWijziging (a : Adoptieverzoek) : Bool :=
  a.geslachtGewijzigd.any fun w => a.verwektMetEigenZaad.any fun v => decide (w ≤ v)

/-- Art. 1:227 lid 4: donorbevruchting "als bedoeld in artikel 1, onder c" van de wet, dus met zaad- of eicellen, met een verklaring over een onbekende donor bij het verzoek. Anders dan art. 1:198 noemt het lid niet alleen sub 1,
en ook niet de geboorteaangifte. -/
@[artikel "1:227" 4]
def Donorbevruchting.lichteAdoptie (d : Donorbevruchting) : Bool := (d.zaadVanDonor || d.eicelVanAnder) && d.verklaring.any fun v => v.donorOnbekend && v.bijAdoptieverzoek

/-- **Is alleen de eicel van een onbekende donor, of was er een verklaring die niet bij de aangifte lag, dan wordt de partner geen moeder door de geboorte, maar adopteert zij wel volgens de lichte maatstaf.** -/
theorem art1_227_lid4_ruimer (d : Dag) (zaad aangifte : Bool) :
    let b : Donorbevruchting := { dag := d, zaadVanDonor := zaad, eicelVanAnder := !zaad, verklaring := some { donorOnbekend := true, bijAangifte := aangifte, bijAdoptieverzoek := true } }
    b.lichteAdoptie = true ∧ b.maaktMoeder = (zaad && aangifte) ∧ { b with verklaring := none }.lichteAdoptie = false ∧
      { b with verklaring := some { donorOnbekend := false, bijAdoptieverzoek := true } }.lichteAdoptie = false := by cases zaad <;> cases aangifte <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Lid 3 of lid 4: normaal moet het belang van het kind blijken; bij een onbekende donor binnen de relatie moet juist blijken dat adoptie er níet mee strookt. Die "maatstaf van het vierde lid"
geldt ook voor wie het kind na een wijziging van het geslacht zelf verwekte, als het binnen de relatie is geboren (art. 1:28c lid 3). -/
@[artikel "1:227" 3, artikel "1:227" 4, artikel "1:28c" 3]
def Adoptieverzoek.belangVoldaan (a : Adoptieverzoek) : Bool :=
  if a.geborenBinnenRelatie && (a.donorbevruchting.any (·.lichteAdoptie) || a.verwekkerNaWijziging) then !a.kennelijkNietInBelang else a.kennelijkBelang && a.nietsMeerTeVerwachten

/-- Alle belemmeringen. Art. 1:227 lid 1: twee mensen samen of één alleen; twee mensen die naar art. 1:41 niet mogen trouwen, kunnen niet samen adopteren. -/
@[artikel "1:227" 1, artikel "1:227" 2, artikel "1:227" 3, artikel "1:227" 4]
def Adoptieverzoek.belemmeringen (a : Adoptieverzoek) : List Adoptiebelemmering :=
  (if a.adoptanten.length == a.vorm.aantal then [] else [.aantalAdoptanten]) ++
  (if a.vorm == .samen && huwelijkVerboden a.onderlingVerwant a.ontheffing then [.adoptantenMogenNietTrouwen] else []) ++
  (if a.genoegSamengeleefd then [] else [.tekortSamengeleefd]) ++
  (if a.belangVoldaan then [] else [.belang]) ++ a.voorwaarden

def Adoptieverzoek.toewijsbaar (a : Adoptieverzoek) : Bool := a.belemmeringen.isEmpty

/-- Een duomoeder die het kind van haar partner adopteert op de dag van de geboorte. -/
def adoptieDuomoeder : Adoptieverzoek :=
  { vorm := .partnerVanOuder, adoptanten := [{ geboren := ⟨1990, 1, 1⟩ }], verzoek := ⟨2024, 2, 9⟩, kindGeboren := ⟨2024, 2, 9⟩, geborenBinnenRelatie := true,
    gelijkGeslacht := true, ouders := [{ spreektTegen := false, partnerVanAdoptant := true, gezag := .metAdoptant }],
    donorbevruchting := some { dag := Datum.nr ⟨2023, 5, 1⟩, verklaring := some { donorOnbekend := true, bijAdoptieverzoek := true } }, kennelijkBelang := false, nietsMeerTeVerwachten := false }

/-- **Een duomoeder kan meteen adopteren; een mannelijke partner in dezelfde positie moet een jaar mee verzorgen.** De vrijstelling van lid 3 van art. 1:228 geldt alleen voor de relatie "van de moeder met een
levensgezel van gelijk geslacht", dus ook niet voor twee mannen. Een mannelijke partner van de moeder kan het kind meestal wel erkennen. -/
theorem art1_228_lid3_ongelijk : adoptieDuomoeder.belemmeringen = [] ∧
    ({ adoptieDuomoeder with gelijkGeslacht := false } : Adoptieverzoek).belemmeringen = [.tekortVerzorgd] := by decide +kernel

/-- **Zonder onbekende donor moet de adoptie in het kennelijk belang zijn én moet het kind van zijn ouders niets meer te verwachten hebben** (art. 1:227 lid 3). Een van beide is te weinig. -/
theorem art1_227_lid3_beide :
    let a : Adoptieverzoek := { adoptieDuomoeder with donorbevruchting := none }
    a.belemmeringen = [.belang] ∧ { a with kennelijkBelang := true }.belemmeringen = [.belang] ∧ { a with nietsMeerTeVerwachten := true }.belemmeringen = [.belang] ∧
      { a with kennelijkBelang := true, nietsMeerTeVerwachten := true }.toewijsbaar = true := by decide +kernel

/-- **Een trans vrouw adopteert het kind dat zij na haar wijziging met eigen zaad verwekte volgens de lichte maatstaf van art. 1:227 lid 4**, al is er geen onbekende donor (art. 1:28c lid 3).
Verwekte zij het de dag ervoor, of is het niet binnen de relatie geboren, dan moet het belang van het kind blijken. Ook met de lichte maatstaf gaat het niet door als de adoptie kennelijk niet
in zijn belang is. -/
theorem art1_28c_lid3_adoptie :
    let a : Adoptieverzoek := { adoptieDuomoeder with donorbevruchting := none, geslachtGewijzigd := some 100, verwektMetEigenZaad := some 100 }
    a.toewijsbaar = true ∧ { a with verwektMetEigenZaad := some 99 }.belemmeringen = [.belang] ∧ { a with verwektMetEigenZaad := none }.belemmeringen = [.belang] ∧
      { a with geslachtGewijzigd := none }.belemmeringen = [.belang] ∧ { a with kennelijkNietInBelang := true }.belemmeringen = [.belang] ∧
      { a with geborenBinnenRelatie := false }.belangVoldaan = false := by decide +kernel

/-- **Achttien jaar verschil is echt achttien**: een dag te weinig is te weinig. -/
theorem art1_228_leeftijdsverschil :
    ({ adoptieDuomoeder with adoptanten := [{ geboren := ⟨2006, 2, 9⟩ }] } : Adoptieverzoek).toewijsbaar = true ∧
      ({ adoptieDuomoeder with adoptanten := [{ geboren := ⟨2006, 2, 10⟩ }] } : Adoptieverzoek).belemmeringen = [.leeftijdsverschil] := by decide +kernel

/-- **Een grootouder kan zijn kleinkind nooit adopteren**, wat het belang van het kind ook is. -/
theorem art1_228_grootouder (a : Adoptieverzoek) (h : a.adoptanten.any (·.grootouder) = true) : a.toewijsbaar = false := by
  simp [Adoptieverzoek.toewijsbaar, Adoptieverzoek.belemmeringen, Adoptieverzoek.voorwaarden, h]

/-- **Tegenspraak van een ouder is een veto, tenzij een van de drie gronden van lid 2 er is en de rechter eraan voorbijgaat.** Het belang van het kind weegt daar niet tegen op. -/
theorem art1_228_veto (a : Adoptieverzoek) (o : Ouderstandpunt) (h : o ∈ a.ouders) (t : o.spreektTegen = true) (g : o.magGepasseerd = false ∨ o.rechterGaatVoorbij = false) : a.toewijsbaar = false := by
  have : a.ouders.any (·.houdtTegen) = true := List.any_eq_true.2 ⟨o, h, by rcases g with g | g <;> simp [Ouderstandpunt.houdtTegen, t, g]⟩
  simp only [Adoptieverzoek.toewijsbaar, Adoptieverzoek.belemmeringen, Adoptieverzoek.voorwaarden, this]
  simp

/-- **Heeft de rechter een grond van lid 2, dan mag hij aan de tegenspraak voorbijgaan, maar hij hoeft niet.** -/
theorem art1_228_lid2_kan (r : Bool) :
    let o : Ouderstandpunt := { spreektTegen := true, nauwelijksSamengeleefd := true, rechterGaatVoorbij := r }
    { adoptieDuomoeder with ouders := o :: adoptieDuomoeder.ouders }.toewijsbaar = r := by cases r <;> decide +kernel

/-- **Samen adopteren doen er precies twee, alleen precies één.** Zonder adoptant, of met drie, gaat het niet. -/
theorem art1_227_lid1_aantal (a : Adoptieverzoek) (h : a.adoptanten.length ≠ a.vorm.aantal) : a.toewijsbaar = false ∧ Adoptievorm.samen.aantal = 2 ∧ Adoptievorm.alleen.aantal = 1 ∧
    Adoptievorm.partnerVanOuder.aantal = 1 := by
  exact ⟨by simp [Adoptieverzoek.toewijsbaar, Adoptieverzoek.belemmeringen, h], rfl, rfl, rfl⟩

/-- **Wie niet mogen trouwen, kunnen niet samen een kind adopteren, en ook niet langs erkenning of vaststelling samen ouder worden**: alle drie rekenen met hetzelfde verbod van art. 1:41 en dezelfde ontheffing. -/
theorem art1_227_beletsel (l : List Huwelijksverwantschap) (o : Bool) (h : huwelijkVerboden l o = true) (a : Adoptieverzoek) (e : Erkenning) (v : Vaststellingsverzoek) :
    { a with vorm := .samen, onderlingVerwant := l, ontheffing := o }.toewijsbaar = false ∧ { e with verwantAanMoeder := l, ontheffing := o }.geldig = false ∧
      { v with verwantAanMoeder := l, ontheffing := o }.toewijsbaar = false := by
  refine ⟨by simp [Adoptieverzoek.toewijsbaar, Adoptieverzoek.belemmeringen, h], by simp [Erkenning.geldig, Erkenning.gebreken, h], by simp [Vaststellingsverzoek.toewijsbaar, Vaststellingsverzoek.uitgesloten, h]⟩

/-- Een echtpaar dat een kind van zeven adopteert dat het al jaren verzorgt; de ouders hebben geen gezag meer. -/
def adoptieEchtpaar : Adoptieverzoek :=
  { vorm := .samen, adoptanten := [{ geboren := ⟨1980, 1, 1⟩ }, { geboren := ⟨1982, 1, 1⟩ }], verzoek := ⟨2024, 2, 9⟩, kindGeboren := ⟨2017, 1, 1⟩, samenlevingSinds := some ⟨2010, 1, 1⟩,
    verzorgingSinds := some ⟨2018, 1, 1⟩, ouders := [{ spreektTegen := false }, { spreektTegen := false }], kennelijkBelang := true, nietsMeerTeVerwachten := true }

/-- **Broer en zus door adoptie mogen met een ontheffing samen adopteren**, zonder ontheffing niet. -/
theorem art1_227_ontheffing (o : Bool) :
    { adoptieEchtpaar with onderlingVerwant := [{ weg := ⟨1, 1⟩, doorAdoptie := true }], ontheffing := o }.belemmeringen = if o then [] else [.adoptantenMogenNietTrouwen] := by
  cases o <;> decide +kernel

/-- **Een eerste verzoek op zijn zeventiende telt nog als hij bij het nieuwe verzoek negentien is.** Wie bij het eerste verzoek al meerderjarig was, ook door een verklaring op grond van art. 1:253ha, kan niet worden geadopteerd. -/
theorem art1_228_eersteVerzoek :
    let a : Adoptieverzoek := { adoptieEchtpaar with kindGeboren := ⟨2005, 1, 1⟩, eersteVerzoek := ⟨2022, 6, 1⟩ }
    a.toewijsbaar = true ∧ { a with eersteVerzoek := a.verzoek }.belemmeringen = [.kindMeerderjarig] ∧ { a with kindMeerderjarigVerklaard := some ⟨2022, 1, 1⟩ }.belemmeringen = [.kindMeerderjarig] ∧
      { a with kindMeerderjarigVerklaard := some ⟨2022, 6, 2⟩ }.toewijsbaar = true := by decide +kernel

/-- **Wie op de dag van het eerste verzoek meerderjarig wordt verklaard, is die dag niet minderjarig meer** (art. 1:228 lid 1 onder a). -/
theorem art1_228_verklaardOpDag : { adoptieEchtpaar with kindGeboren := ⟨2007, 1, 1⟩, kindMeerderjarigVerklaard := some adoptieEchtpaar.verzoek }.belemmeringen = [.kindMeerderjarig] := by decide +kernel

/-- **Een kind van twaalf houdt de adoptie met zijn bezwaar tegen; een jonger kind alleen als het zijn belangen redelijk kan waarderen** (art. 1:228 lid 1 onder a). Het verzoek is van 9 februari 2024. -/
theorem art1_228_bezwaar :
    let a (geboren : Datum) (oordeelt : Bool) : Adoptieverzoek := { adoptieEchtpaar with kindGeboren := geboren, bezwaarKind := true, jongKindOordeelt := oordeelt }
    (a ⟨2012, 2, 9⟩ false).belemmeringen = [.bezwaarKind] ∧ (a ⟨2012, 2, 10⟩ false).toewijsbaar = true ∧ (a ⟨2012, 2, 10⟩ true).belemmeringen = [.bezwaarKind] := by decide +kernel

/-- **Elk van de adoptanten moet achttien jaar ouder zijn dan het kind** (onder c), **en de moeder moet bij het verzoek zestien zijn** (onder e): op haar zestiende verjaardag kan het. -/
theorem art1_228_leeftijden :
    { adoptieEchtpaar with adoptanten := [{ geboren := ⟨1980, 1, 1⟩ }, { geboren := ⟨1999, 1, 2⟩ }] }.belemmeringen = [.leeftijdsverschil] ∧
      { adoptieEchtpaar with moederGeboren := some ⟨2008, 2, 9⟩ }.toewijsbaar = true ∧ { adoptieEchtpaar with moederGeboren := some ⟨2008, 2, 10⟩ }.belemmeringen = [.moederJongerDanZestien] := by decide +kernel

/-- **Twee adoptanten moeten op de dag van het verzoek drie jaar samenleven, en een stiefouder met de ouder ook, tenzij het kind binnen hun relatie is geboren; wie alleen adopteert, hoeft met niemand samen te leven** (art. 1:227 lid 2). -/
theorem art1_227_lid2_drieJaar :
    let a (sinds : Option Datum) : Adoptieverzoek := { adoptieEchtpaar with samenlevingSinds := sinds }
    (a (some ⟨2021, 2, 9⟩)).toewijsbaar = true ∧ (a (some ⟨2021, 2, 10⟩)).belemmeringen = [.tekortSamengeleefd] ∧ (a none).belemmeringen = [.tekortSamengeleefd] ∧
      { a none with vorm := .partnerVanOuder }.genoegSamengeleefd = false ∧ { a none with vorm := .partnerVanOuder, geborenBinnenRelatie := true }.genoegSamengeleefd = true ∧ { a none with vorm := .alleen, adoptanten := [{ geboren := ⟨1980, 1, 1⟩ }] }.toewijsbaar = true := by decide +kernel

/-- **Bij stiefouderadoptie moet de blijvende ouder juist wel gezag hebben**, alleen of met de adoptant; de andere ouder niet. Adopteert een vreemde, dan heeft geen ouder gezag. -/
theorem art1_228_gezag (g : Oudergezag) :
    let o : Ouderstandpunt := { spreektTegen := false, partnerVanAdoptant := true, gezag := g }
    ({ adoptieDuomoeder with ouders := [o] }.toewijsbaar = true ↔ g = .alleen ∨ g = .metAdoptant) ∧
      ({ adoptieDuomoeder with ouders := adoptieDuomoeder.ouders ++ [{ o with partnerVanAdoptant := false }] }.toewijsbaar = true ↔ g = .geen) ∧
      ({ adoptieEchtpaar with ouders := [{ o with partnerVanAdoptant := false }] }.toewijsbaar = true ↔ g = .geen) := by cases g <;> decide +kernel

/-- Een stiefouder kan niet adopteren zonder dat de ouder zelf erbij staat: iemand moet het gezag houden. -/
theorem art1_228_blijvendeOuder : { adoptieDuomoeder with ouders := [] }.belemmeringen = [.gezag] := by decide +kernel

/-- **Een kind dat bij het verzoek tien maanden wordt verzorgd, kan worden geadopteerd zodra het jaar vol is.** Was de verzorging zeventig dagen onderbroken, dan is het jaar later vol. -/
theorem art1_228_jaar :
    let a (u : Datum) (n : Nat) : Adoptieverzoek := { adoptieEchtpaar with verzorgingSinds := some ⟨2023, 4, 9⟩, uitspraak := u, verzorgingOnderbroken := n }
    (a ⟨2024, 4, 8⟩ 0).belemmeringen = [.tekortVerzorgd] ∧ (a ⟨2024, 4, 9⟩ 0).toewijsbaar = true ∧ (a ⟨2024, 6, 9⟩ 70).belemmeringen = [.tekortVerzorgd] ∧ (a ⟨2024, 7, 1⟩ 70).toewijsbaar = true := by
  decide +kernel

/-- Wie de rechter hoort voordat hij voornamen vaststelt. -/
@[artikel "1:227" 5]
inductive Voornamengehoorde where
  | adoptanten
  | kind
  deriving DecidableEq, Repr

/-- Art. 1:227 lid 5: "de adoptant of adoptanten en het kind, indien dat twaalf jaren of ouder is". -/
@[artikel "1:227" 5]
def art1_227_lid5_horen (leeftijdKind : Nat) : List Voornamengehoorde := .adoptanten :: if 12 ≤ leeftijdKind then [.kind] else []

/-- Art. 1:227 lid 5: de voornamen na de adoptiebeschikking. Zijn zij "niet bekend" (`bekend = []`), dan stelt de rechter er "een of meer" vast, nadat hij de betrokkenen heeft gehoord. `none`: hij heeft dat nog niet geldig gedaan. -/
@[artikel "1:227" 5]
def art1_227_lid5_voornamen (bekend : List String) (leeftijdKind : Nat) (gehoord : List Voornamengehoorde) (vastgesteld : List String) : Option (List String) :=
  if !bekend.isEmpty then some bekend
  else if (art1_227_lid5_horen leeftijdKind).all gehoord.contains && !vastgesteld.isEmpty then some vastgesteld else none

/-- **De rechter geeft alleen een naam aan een kind dat er geen heeft, en hoort dan een kind van twaalf ook zelf.** Bij een jonger kind volstaan de adoptanten. -/
theorem art1_227_lid5_wieHoren (n : String) (ns v : List String) (g : List Voornamengehoorde) (l : Nat) :
    art1_227_lid5_voornamen (n :: ns) l g v = some (n :: ns) ∧ art1_227_lid5_voornamen [] 11 [.adoptanten] [n] = some [n] ∧ art1_227_lid5_voornamen [] 12 [.adoptanten] [n] = none ∧
      art1_227_lid5_voornamen [] 12 [.adoptanten, .kind] [n] = some [n] ∧ art1_227_lid5_voornamen [] 5 [] [n] = none ∧ art1_227_lid5_voornamen [] l g [] = none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by simp [art1_227_lid5_voornamen]⟩

/-- Lid 6: "In zaken van adoptie is de minderjarige ouder bekwaam in rechte op te treden." Een ander die minderjarig is, en die ouder in een andere zaak, is dat naar dit lid niet. -/
@[artikel "1:227" 6]
def art1_227_lid6_bekwaam (adoptiezaak isOuder : Bool) (geboren op : Datum) (meerderjarigVerklaard : Bool := false) : Bool :=
  (adoptiezaak && isOuder) || !art1_233_minderjarig geboren op meerderjarigVerklaard

/-- **Een moeder van vijftien kan zelf tegen de adoptie van haar kind optreden**, al kan het verzoek dan ook daarom niet slagen (art. 1:228 lid 1 onder e). In een andere zaak is zij niet bekwaam. -/
theorem art1_227_lid6_vijftien :
    let geboren : Datum := ⟨2008, 6, 1⟩
    art1_227_lid6_bekwaam true true geboren ⟨2024, 2, 9⟩ = true ∧ art1_227_lid6_bekwaam false true geboren ⟨2024, 2, 9⟩ = false ∧ art1_227_lid6_bekwaam true false geboren ⟨2024, 2, 9⟩ = false ∧
      { adoptieEchtpaar with moederGeboren := some geboren }.belemmeringen = [.moederJongerDanZestien] := by decide +kernel

/-! ## Gevolgen (art. 1:229 en 1:230) -/

/-- Art. 1:229 lid 2 en 3: de familierechtelijke banden van het kind die door de adoptie ophouden: alle, behalve die met de ouder wiens partner adopteert. -/
@[artikel "1:229" 2, artikel "1:229" 3]
def Stamboom.vervaltDoorAdoptie (s : Stamboom) (kind : Nat) (blijvendeOuder : Option Nat) : Stamboom :=
  s.filter fun b => b.kind == kind && b.grond.teltAlsGeboorte && some b.ouder != blijvendeOuder

/-- Art. 1:229: de ouderbanden na adoptie. De oude banden vallen weg (lid 2), behalve die met de ouder wiens partner adopteert (lid 3). Van een band door geboorte blijft over dat zij er van nature is; dat telt voor het
huwelijksverbod van art. 1:41 ("hetzij van nature"). `nietVanNature`: ouders die alleen door hun huwelijk of partnerschap met de moeder ouder zijn (`Oudergrond.partnerVanMoeder`), zonder biologische band, zoals een duomoeder; van hun band blijft niets over. -/
@[artikel "1:229" 1, artikel "1:229" 2, artikel "1:229" 3]
def Stamboom.naAdoptie (s : Stamboom) (kind : Nat) (adoptanten : List Nat) (blijvendeOuder : Option Nat) (nietVanNature : List Nat := []) : Stamboom :=
  s.filterMap (fun b => if !(s.vervaltDoorAdoptie kind blijvendeOuder).contains b then some b else if b.grond == .geboorte && !nietVanNature.contains b.ouder then some { b with grond := .alleenBiologisch } else none) ++
    adoptanten.map (⟨·, kind, .adoptie⟩)

/-- **Na adoptie zijn oorspronkelijke ouders en broers geen familie meer, na stiefouderadoptie de achterblijvende ouder wel.** Kinderen 3 en 4 van 1 en 2; 3 wordt geadopteerd door 9. -/
theorem art1_229_familie :
    let s : Stamboom := [⟨1, 3, .geboorte⟩, ⟨2, 3, .geboorte⟩, ⟨1, 4, .geboorte⟩, ⟨2, 4, .geboorte⟩]
    (s.naAdoptie 3 [9] none).verwantschap 3 4 = none ∧ (s.naAdoptie 3 [9] none).verwantschap 9 3 = some ⟨0, 1⟩ ∧
      (s.naAdoptie 3 [9] (some 2)).verwantschap 3 4 = some ⟨1, 1⟩ ∧ (s.naAdoptie 3 [9] (some 2)).verwantschap 1 3 = none := by decide +kernel

/-- **Een geadopteerd kind mag nog steeds niet met zijn broer of ouder van geboorte trouwen**, al zijn zij geen familie meer. Was de band er alleen door erkenning, dan houdt de adoptie ook het huwelijksverbod op. -/
theorem art1_229_huwelijk :
    let s : Stamboom := [⟨1, 3, .geboorte⟩, ⟨1, 4, .geboorte⟩, ⟨2, 3, .erkenning⟩, ⟨2, 5, .geboorte⟩]
    let na := s.naAdoptie 3 [9] none
    huwelijkVerboden (na.huwelijksverwantschappen 3 4) true = true ∧ huwelijkVerboden (na.huwelijksverwantschappen 1 3) true = true ∧
      huwelijkVerboden (s.huwelijksverwantschappen 3 5) false = true ∧ huwelijkVerboden (na.huwelijksverwantschappen 3 5) false = false := by decide +kernel

/-- **Na adoptie mag een kind van twee moeders trouwen met het eigen kind van de moeder die het niet baarde**, want van nature zijn zij geen familie; voor de adoptie mocht het niet. Met een kind van zijn geboortemoeder mag het nog steeds niet. Kind 3 van
geboortemoeder 1 en duomoeder 2; 4 is een kind van 1, 5 van 2; 9 adopteert kind 3. -/
theorem art1_229_duomoeder :
    let s : Stamboom := [⟨1, 3, .geboorte⟩, ⟨2, 3, Oudergrond.partnerVanMoeder.band⟩, ⟨1, 4, .geboorte⟩, ⟨2, 5, .geboorte⟩]
    let na := s.naAdoptie 3 [9] none [2]
    huwelijkVerboden (s.huwelijksverwantschappen 3 5) false = true ∧ huwelijkVerboden (na.huwelijksverwantschappen 3 5) false = false ∧ huwelijkVerboden (na.huwelijksverwantschappen 3 4) false = true ∧
      huwelijkVerboden ((s.naAdoptie 3 [9] none).huwelijksverwantschappen 3 5) false = true := by decide +kernel

/-- Art. 1:229 lid 5: heeft het kind "op het tijdstip van de adoptie omgang" met een ouder wiens band ophoudt, dan "kan de rechtbank bepalen" dat zij recht op omgang houden. De grenzen daarvan staan bij `Adoptieomgang`. -/
@[artikel "1:229" 5]
def art1_229_omgangBlijft (omgangBijAdoptie bandVervalt rechterBepaalt : Bool) : Bool := omgangBijAdoptie && bandVervalt && rechterBepaalt

/-- Art. 1:230 lid 1 en 2: vanaf wanneer de adoptie werkt. In beginsel vanaf gewijsde; voor een kind uit de relatie terug tot de geboorte (verzoek vooraf) of tot het verzoek (binnen zes maanden na de
geboorte), tenzij de adoptie een band met een andere ouder verbreekt. -/
@[artikel "1:230" 1, artikel "1:230" 2]
def art1_230_werktVanaf (geborenBinnenRelatie verbreektAndereBand : Bool) (geboren verzoek gewijsde : Dag) : Dag :=
  if geborenBinnenRelatie && !verbreektAndereBand then
    if verzoek < geboren then geboren else if verzoek ≤ Kalender.maandenLater geboren 6 then verzoek else gewijsde
  else gewijsde

/-- **Een verzoek de dag vóór de geboorte werkt vanaf de geboorte, een verzoek na zes maanden en een dag pas vanaf de uitspraak.** -/
theorem art1_230_voorbeelden :
    let geboren := Datum.nr ⟨2024, 1, 10⟩; let gewijsde := Datum.nr ⟨2024, 12, 1⟩
    art1_230_werktVanaf true false geboren (Datum.nr ⟨2024, 1, 9⟩) gewijsde = geboren ∧
      art1_230_werktVanaf true false geboren (Datum.nr ⟨2024, 7, 10⟩) gewijsde = Datum.nr ⟨2024, 7, 10⟩ ∧
      art1_230_werktVanaf true false geboren (Datum.nr ⟨2024, 7, 11⟩) gewijsde = gewijsde := by decide +kernel

/-- **Verzoekt de duomoeder op de dag van de geboorte, dan is zij vanaf die dag moeder**, hoe lang de procedure ook duurt (art. 1:230 lid 2). -/
theorem art1_230_duomoeder (gewijsde : Dag) :
    art1_230_werktVanaf adoptieDuomoeder.geborenBinnenRelatie false adoptieDuomoeder.kindGeboren.nr adoptieDuomoeder.verzoek.nr gewijsde = adoptieDuomoeder.kindGeboren.nr := by
  have h : adoptieDuomoeder.verzoek.nr = adoptieDuomoeder.kindGeboren.nr := by decide +kernel
  have k : adoptieDuomoeder.kindGeboren.nr ≤ Kalender.maandenLater adoptieDuomoeder.kindGeboren.nr 6 := by decide +kernel
  have r : adoptieDuomoeder.geborenBinnenRelatie = true := rfl
  simp [art1_230_werktVanaf, h, k, r]

/-- **Verbreekt de adoptie een band met een andere ouder, of is het kind niet uit de relatie, dan werkt zij pas vanaf de uitspraak**, ook als het verzoek van voor de geboorte is. -/
theorem art1_230_geenTerugwerking (r : Bool) (geboren verzoek gewijsde : Dag) :
    art1_230_werktVanaf r true geboren verzoek gewijsde = gewijsde ∧ art1_230_werktVanaf false r geboren verzoek gewijsde = gewijsde := by
  simp [art1_230_werktVanaf]

/-- Lid 2, laatste zin: is de adoptant "na indiening van het verzoek" overleden, dan kan de adoptie toch worden uitgesproken, maar alleen "in het geval, bedoeld in de eerste volzin". Dat is hier gelezen als elk verzoek voor een
kind uit de relatie dat voor de geboorte of uiterlijk zes maanden erna is gedaan. Gekozen lezing: ook als een band met een andere ouder wordt verbroken, want de tweede zin zet alleen "het bepaalde in de eerste volzin" opzij, dus de
terugwerkende kracht. Andere lezing: dan is er geen geval van de eerste zin, en gaat de adoptie na het overlijden niet door. -/
@[artikel "1:230" 2]
def art1_230_naOverlijden (geborenBinnenRelatie : Bool) (geboren verzoek overleden : Dag) : Bool :=
  geborenBinnenRelatie && decide (verzoek ≤ Kalender.maandenLater geboren 6) && decide (verzoek ≤ overleden)

/-- **Sterft de adoptant de dag voordat het verzoek binnenkomt, dan is adoptie niet meer mogelijk; sterft hij de dag erna, dan wel.** Alleen voor een kind uit de relatie, en alleen bij een verzoek binnen zes maanden na de geboorte. -/
theorem art1_230_overleden :
    let geboren := Datum.nr ⟨2024, 1, 10⟩; let dag (d : Datum) := d.nr
    art1_230_naOverlijden true geboren (dag ⟨2024, 3, 2⟩) (dag ⟨2024, 3, 1⟩) = false ∧ art1_230_naOverlijden true geboren (dag ⟨2024, 3, 2⟩) (dag ⟨2024, 3, 3⟩) = true ∧
      art1_230_naOverlijden true geboren (dag ⟨2024, 7, 10⟩) (dag ⟨2024, 8, 1⟩) = true ∧ art1_230_naOverlijden true geboren (dag ⟨2024, 7, 11⟩) (dag ⟨2024, 8, 1⟩) = false ∧
      art1_230_naOverlijden false geboren (dag ⟨2024, 3, 2⟩) (dag ⟨2024, 3, 3⟩) = false := by decide +kernel

/-- **Sterft de adoptant op de dag van het verzoek zelf, dan kan de adoptie nog**, mits dat verzoek hoogstens zes maanden na de geboorte is. -/
theorem art1_230_overledenOpDag (geboren verzoek : Dag) : art1_230_naOverlijden true geboren verzoek verzoek = true ↔ verzoek ≤ Kalender.maandenLater geboren 6 := by
  simp [art1_230_naOverlijden]

/-- Lid 3: een uitgesproken adoptie "blijft haar gevolgen behouden", ook al had de rechter de voorwaarden van art. 1:228 "ten onrechte als vervuld" aangenomen. Welke daarvan ontbraken (`_ontbraken`), maakt dus niet uit. Art. 1:232
lid 3: hetzelfde voor een uitgesproken herroeping. -/
@[artikel "1:230" 3, artikel "1:232" 3]
def art1_230_lid3_blijft (uitgesproken : Bool) (_ontbraken : List Adoptiebelemmering) : Bool := uitgesproken

/-- **Blijkt later dat het kind bij het verzoek al meerderjarig was, dan blijft het toch geadopteerd**, al had de rechter het verzoek moeten afwijzen. -/
theorem art1_230_lid3_ondanksGebrek (a : Adoptieverzoek) (h : a.kindMinderjarig = false) : a.toewijsbaar = false ∧ art1_230_lid3_blijft true a.voorwaarden = true := by
  simp [Adoptieverzoek.toewijsbaar, Adoptieverzoek.belemmeringen, Adoptieverzoek.voorwaarden, h, art1_230_lid3_blijft]

/-! ## Herroeping (art. 1:231 en 1:232) -/

/-- Art. 1:231: herroeping "op verzoek van de geadopteerde", niet van een ander, "niet eerder dan twee jaren en niet later dan vijf jaren na de dag, waarop de geadopteerde meerderjarig is geworden". Dat is de achttiende verjaardag of,
na een verklaring op grond van art. 1:253ha, de dag van die verklaring. -/
@[artikel "1:231" 1, artikel "1:231" 2]
def art1_231_herroepbaar (doorGeadopteerde : Bool) (meerderjarigOp verzoek : Datum) (kennelijkBelang rechterOvertuigd : Bool) : Bool :=
  doorGeadopteerde && decide ((meerderjarigOp.plusJaren 2).nr ≤ verzoek.nr) && decide (verzoek.nr ≤ (meerderjarigOp.plusJaren 5).nr) && kennelijkBelang && rechterOvertuigd

/-- **Herroepen kan alleen van twee tot en met vijf jaar na de meerderjarigheid**, en alleen de geadopteerde kan het vragen. Wie op zijn achttiende meerderjarig werd, heeft daarvoor de tijd van zijn twintigste tot en met zijn
drieëntwintigste verjaardag. -/
theorem art1_231_venster :
    let m : Datum := ⟨2020, 2, 9⟩
    [(⟨2022, 2, 8⟩ : Datum), ⟨2022, 2, 9⟩, ⟨2025, 2, 9⟩, ⟨2025, 2, 10⟩].map (art1_231_herroepbaar true m · true true) = [false, true, true, false] ∧
      ∀ op k r, art1_231_herroepbaar false m op k r = false := ⟨by decide +kernel, fun _ _ _ => rfl⟩

/-- Art. 1:232 lid 1 en 2: de ouderbanden na de herroeping van de adoptie door deze adoptanten. Hun band met het kind houdt op, een andere adoptie blijft; wat door de adoptie was opgehouden (`vervallen`:
`Stamboom.vervaltDoorAdoptie`), herleeft. -/
@[artikel "1:232" 1, artikel "1:232" 2]
def Stamboom.naHerroeping (na : Stamboom) (kind : Nat) (adoptanten : List Nat) (vervallen : Stamboom) : Stamboom :=
  na.filter (fun b => !(b.kind == kind && b.grond == .adoptie && adoptanten.contains b.ouder)) ++ vervallen

/-- **Na herroeping zijn de familierechtelijke banden weer precies die van voor de adoptie**, ook als het kind al eerder door een ander was geadopteerd. -/
theorem art1_232_herleeft (s : Stamboom) (kind : Nat) (adoptanten : List Nat) (blijvend : Option Nat) (nn : List Nat) (h : ∀ a ∈ adoptanten, (⟨a, kind, .adoptie⟩ : Ouderband) ∉ s) (b : Ouderband) :
    b ∈ ((s.naAdoptie kind adoptanten blijvend nn).naHerroeping kind adoptanten (s.vervaltDoorAdoptie kind blijvend)).familierechtelijk ↔ b ∈ s.familierechtelijk := by
  have m (c : Ouderband) : c ∈ s.vervaltDoorAdoptie kind blijvend ↔ c ∈ s ∧ ((c.kind = kind ∧ c.grond.teltAlsGeboorte = true) ∧ some c.ouder ≠ blijvend) := by
    simp [Stamboom.vervaltDoorAdoptie, List.mem_filter]
  simp only [Stamboom.familierechtelijk, Stamboom.naHerroeping, Stamboom.naAdoptie, List.mem_filter, List.mem_append, List.mem_filterMap, List.mem_map]
  constructor
  · rintro ⟨⟨⟨c, hc, e⟩ | ⟨a, ha, rfl⟩, n⟩ | v, t⟩
    · by_cases w : c ∈ s.vervaltDoorAdoptie kind blijvend
      · by_cases g : c.grond = .geboorte ∧ c.ouder ∉ nn
        · simp [w, g] at e; subst e; simp [Ouderschapsgrond.teltAlsGeboorte] at t
        · simp [w, g] at e
      · simp [w] at e; subst e; exact ⟨hc, t⟩
    · simp [ha] at n
    · exact ⟨((m b).1 v).1, t⟩
  · rintro ⟨hb, t⟩
    refine ⟨?_, t⟩
    by_cases w : b ∈ s.vervaltDoorAdoptie kind blijvend
    · exact .inr w
    · refine .inl ⟨.inl ⟨b, hb, by simp [w]⟩, ?_⟩
      obtain ⟨o, k, g⟩ := b
      by_cases x : k = kind ∧ g = .adoptie ∧ o ∈ adoptanten
      · obtain ⟨rfl, rfl, y⟩ := x
        exact absurd hb (h o y)
      · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, List.contains_eq_mem, decide_eq_false_iff_not, ne_eq]
        by_cases p : k = kind <;> by_cases q : g = .adoptie <;> simp_all

/-- **Wie na zijn adoptiefmoeder ook door haar partner is geadopteerd en alleen die tweede adoptie herroept, blijft kind van zijn adoptiefmoeder.** Kind 3, adoptiefmoeder 5, haar partner 6. -/
theorem art1_232_tweedeAdoptie :
    let s : Stamboom := [⟨5, 3, .adoptie⟩]
    let na := (s.naAdoptie 3 [6] (some 5)).naHerroeping 3 [6] (s.vervaltDoorAdoptie 3 (some 5))
    na.verwantschap 5 3 = some ⟨0, 1⟩ ∧ na.verwantschap 6 3 = none ∧ (s.naAdoptie 3 [6] (some 5)).verwantschap 6 3 = some ⟨0, 1⟩ := by decide +kernel

/-- Art. 1:232 lid 3: vanaf welke dag de herroeping werkt, met art. 1:230 lid 1 en 2 "overeenkomstig". -/
@[artikel "1:232" 3]
def art1_232_werktVanaf (geborenBinnenRelatie verbreektAndereBand : Bool) (geboren verzoek gewijsde : Dag) : Dag := art1_230_werktVanaf geborenBinnenRelatie verbreektAndereBand geboren verzoek gewijsde

/-- De ouderbanden op een dag, als de herroeping vanaf `werktVanaf` geldt. -/
@[artikel "1:232" 1, artikel "1:232" 2, artikel "1:232" 3]
def Stamboom.bijHerroepingOp (na : Stamboom) (kind : Nat) (adoptanten : List Nat) (vervallen : Stamboom) (werktVanaf op : Dag) : Stamboom :=
  if werktVanaf ≤ op then na.naHerroeping kind adoptanten vervallen else na

/-- **Komt het verzoek tot herroeping later dan zes maanden na de geboorte (`z`), dan werkt zij pas vanaf de dag dat de uitspraak onherroepelijk is.** Dat is zo bij een geadopteerde die al twee jaar meerderjarig is; zie het geval in `art1_232_verzoekLaat`. De dag
ervoor is hij dus nog kind van zijn adoptiefouders. -/
theorem art1_232_lid3_nietTerug (r x : Bool) (geboren verzoek gewijsde : Dag) (h : geboren ≤ verzoek) (z : Kalender.maandenLater geboren 6 < verzoek) (na : Stamboom) (k : Nat) (l : List Nat) (w : Stamboom) :
    art1_232_werktVanaf r x geboren verzoek gewijsde = gewijsde ∧ ∀ op, op < gewijsde → na.bijHerroepingOp k l w (art1_232_werktVanaf r x geboren verzoek gewijsde) op = na := by
  have e : art1_232_werktVanaf r x geboren verzoek gewijsde = gewijsde := by
    simp [art1_232_werktVanaf, art1_230_werktVanaf, Nat.not_lt.2 h, Nat.not_le.2 z]
  exact ⟨e, fun op g => by simp [Stamboom.bijHerroepingOp, e, Nat.not_le.2 g]⟩

/-- **Wie op 1 januari 2004 is geboren, kan op zijn vroegst op 1 januari 2024 herroeping vragen, ver na de zes maanden van art. 1:230 lid 2.** -/
theorem art1_232_verzoekLaat :
    let g : Datum := ⟨2004, 1, 1⟩; let v : Datum := ⟨2024, 1, 1⟩
    art1_231_herroepbaar true (g.plusJaren 18) v true true = true ∧ art1_231_herroepbaar true (g.plusJaren 18) ⟨2023, 12, 31⟩ true true = false ∧ g.nr ≤ v.nr ∧ Kalender.maandenLater g.nr 6 < v.nr := by decide +kernel

vereist WetDonorgegevensKunstmatigeBevruchting art "1" voor Donorbevruchting.lichteAdoptie omdat "art. 1:227 lid 4: donorbevruchting met onbekende donor"

end Wetgeving.BurgerlijkWetboek
