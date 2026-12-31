import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Afstamming
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Artikelnummer

/-!
# Burgerlijk Wetboek Boek 1, titel 12: adoptie (art. 1:227–1:232)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

`Adoptieverzoek.belemmeringen` geeft alles wat aan toewijzing in de weg staat. Het belang van het kind en de vraag of het nog iets van zijn ouders te
verwachten heeft, zijn oordelen van de rechter en komen als invoer binnen.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Wat een oorspronkelijke ouder ertegen inbrengt. -/
@[artikel "1:228" 1, artikel "1:228" 2]
structure Ouderstandpunt where
  spreektTegen : Bool
  /-- Lid 2 onder a. -/
  nauwelijksSamengeleefd : Bool := false
  /-- Lid 2 onder b. -/
  gezagMisbruiktOfVerwaarloosd : Bool := false
  /-- Lid 2 onder c: artikelen van het Wetboek van Strafrecht waarvoor hij onherroepelijk is veroordeeld, gepleegd tegen het kind. -/
  veroordeeldWegens : List WetboekVanStrafrecht.Artikelnr := []
  heeftGezag : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:228 lid 2 onder c: de titels XIII tot en met XV en XVIII tot en met XX van Boek 2 van het Wetboek van Strafrecht. -/
@[artikel "1:228" 2]
def art1_228_lid2_titels : List WetboekVanStrafrecht.TitelBoek2 := [.XIII, .XIV, .XV, .XVIII, .XIX, .XIXA, .XX]

@[artikel "1:228" 2]
def art1_228_lid2_misdrijf (a : WetboekVanStrafrecht.Artikelnr) : Bool := art1_228_lid2_titels.any (·.artikelen.bevat a)

open WetboekVanStrafrecht.Notatie in
/-- **Een ouder die het kind door schuld doodt of verwondt, houdt zijn stem; een ouder die het mishandelt niet.** Opzetverkrachting (243), mishandeling (300) en verlating (255) staan in de lijst, dood
door schuld (307, titel XXI) en diefstal (310) niet. -/
theorem art1_228_lid2_grens :
    ([sr!"243", sr!"255", sr!"285", sr!"287", sr!"300"].all art1_228_lid2_misdrijf) = true ∧ ([sr!"307", sr!"310"].any art1_228_lid2_misdrijf) = false := by decide

/-- Lid 2: de rechter kan aan de tegenspraak voorbijgaan. -/
@[artikel "1:228" 2]
def Ouderstandpunt.magGepasseerd (o : Ouderstandpunt) : Bool :=
  o.nauwelijksSamengeleefd || o.gezagMisbruiktOfVerwaarloosd || o.veroordeeldWegens.any art1_228_lid2_misdrijf

/-- Wie adopteert. -/
@[artikel "1:227" 1, artikel "1:227" 2]
inductive Adoptievorm where
  | alleen
  | samen
  /-- Echtgenoot, geregistreerde partner of andere levensgezel van een ouder. -/
  | partnerVanOuder
  deriving DecidableEq, Repr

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
  /-- Verwantschap tussen twee adoptanten onderling. -/
  onderlingVerwant : Option Verwantschap := none
  verzoek : Datum
  kindGeboren : Datum
  /-- Onafgebroken samenleving, met elkaar of met de ouder, sinds deze dag. -/
  samenlevingSinds : Option Datum := none
  /-- Verzorging en opvoeding door de adoptant(en), of samen met de ouder, sinds deze dag. -/
  verzorgingSinds : Option Datum := none
  /-- Het kind is of wordt geboren binnen de relatie van de adoptant en de ouder. -/
  geborenBinnenRelatie : Bool := false
  /-- Die relatie is met een levensgezel van gelijk geslacht als de moeder (art. 1:228 lid 3). -/
  gelijkGeslacht : Bool := false
  /-- Verklaring dat het kind door donorbevruchting met een onbekende donor is verwekt (art. 1:227 lid 4). -/
  donorverklaring : Bool := false
  /-- De dag waarop de adoptant het kind zelf heeft verwekt, of instemde met "een daad die de verwekking van het kind met eigen zaad tot gevolg heeft gehad" (art. 1:28c lid 3). -/
  verwektMetEigenZaad : Option Dag := none
  /-- De dag vanaf wanneer de wijziging van het geslacht van de adoptant werkt (art. 1:28c lid 1). -/
  geslachtGewijzigd : Option Dag := none
  bezwaarKind : Bool := false
  /-- Een kind onder de twaalf dat zijn belangen redelijk kan waarderen. -/
  jongKindOordeelt : Bool := false
  ouders : List Ouderstandpunt := []
  /-- Geboortedatum van de moeder. -/
  moederGeboren : Option Datum := none
  /-- Bij `partnerVanOuder`: de ouder heeft alleen of samen met de adoptant het gezag. -/
  ouderHeeftGezagMetAdoptant : Bool := false
  kennelijkBelang : Bool
  /-- Lid 3: het kind heeft van zijn ouders als ouder niets meer te verwachten. -/
  nietsMeerTeVerwachten : Bool
  /-- Lid 4: de adoptie is kennelijk niet in het belang van het kind. -/
  kennelijkNietInBelang : Bool := false
  deriving DecidableEq, Repr

/-- Wat aan toewijzing in de weg staat. -/
@[artikel "1:227", artikel "1:228" 1]
inductive Adoptiebelemmering where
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

/-- Art. 1:228 lid 1: de voorwaarden a tot en met g waaraan niet is voldaan. Lid 3: het jaar van verzorging geldt niet voor een kind geboren binnen een relatie van
twee vrouwen. -/
@[artikel "1:228" 1, artikel "1:228" 2, artikel "1:228" 3]
def Adoptieverzoek.voorwaarden (a : Adoptieverzoek) : List Adoptiebelemmering :=
  (if art1_233_minderjarig a.kindGeboren a.verzoek then [] else [.kindMeerderjarig]) ++
  (if a.bezwaarKind && (a.kindGeboren.leeftijdBereikt a.verzoek 12 || a.jongKindOordeelt) then [.bezwaarKind] else []) ++
  (if a.adoptanten.any (·.grootouder) then [.kleinkind] else []) ++
  (if a.adoptanten.all (·.geboren.leeftijdBereikt a.kindGeboren 18) then [] else [.leeftijdsverschil]) ++
  (if a.ouders.any (fun o => o.spreektTegen && !o.magGepasseerd) then [.tegenspraak] else []) ++
  (if a.moederGeboren.any (!·.leeftijdBereikt a.verzoek 16) then [.moederJongerDanZestien] else []) ++
  (if a.verzorgingSinds.any (·.leeftijdBereikt a.verzoek 1) || (a.geborenBinnenRelatie && a.gelijkGeslacht) then [] else [.tekortVerzorgd]) ++
  (if (match a.vorm with
      | .partnerVanOuder => a.ouderHeeftGezagMetAdoptant && a.ouders.all (!·.heeftGezag)
      | _ => a.ouders.all (!·.heeftGezag)) then [] else [.gezag])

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

/-- Lid 3 of lid 4: normaal moet het belang van het kind blijken; bij een onbekende donor binnen de relatie moet juist blijken dat adoptie er níet mee strookt. Die "maatstaf van het vierde lid"
geldt ook voor wie het kind na een wijziging van het geslacht zelf verwekte, als het binnen de relatie is geboren (art. 1:28c lid 3). -/
@[artikel "1:227" 3, artikel "1:227" 4, artikel "1:28c" 3]
def Adoptieverzoek.belangVoldaan (a : Adoptieverzoek) : Bool :=
  if a.geborenBinnenRelatie && (a.donorverklaring || a.verwekkerNaWijziging) then !a.kennelijkNietInBelang else a.kennelijkBelang && a.nietsMeerTeVerwachten

/-- Alle belemmeringen. Art. 1:227 lid 1: twee mensen die naar art. 1:41 niet mogen trouwen, kunnen niet samen adopteren. -/
@[artikel "1:227" 1, artikel "1:227" 2, artikel "1:227" 3, artikel "1:227" 4]
def Adoptieverzoek.belemmeringen (a : Adoptieverzoek) : List Adoptiebelemmering :=
  (if a.vorm == .samen && a.onderlingVerwant.any (art1_41_verboden · false false) then [.adoptantenMogenNietTrouwen] else []) ++
  (if a.genoegSamengeleefd then [] else [.tekortSamengeleefd]) ++
  (if a.belangVoldaan then [] else [.belang]) ++ a.voorwaarden

def Adoptieverzoek.toewijsbaar (a : Adoptieverzoek) : Bool := a.belemmeringen.isEmpty

/-- Een duomoeder die het kind van haar partner adopteert op de dag van de geboorte. -/
def adoptieDuomoeder : Adoptieverzoek :=
  { vorm := .partnerVanOuder, adoptanten := [{ geboren := ⟨1990, 1, 1⟩ }], verzoek := ⟨2024, 2, 9⟩, kindGeboren := ⟨2024, 2, 9⟩, geborenBinnenRelatie := true,
    gelijkGeslacht := true, donorverklaring := true, ouderHeeftGezagMetAdoptant := true, kennelijkBelang := false, nietsMeerTeVerwachten := false }

/-- **Een duomoeder kan meteen adopteren; een mannelijke partner in dezelfde positie moet een jaar mee verzorgen.** De vrijstelling van lid 3 van art. 1:228 geldt alleen "van gelijk geslacht". Hij kan het
kind meestal wel erkennen. -/
theorem art1_228_lid3_ongelijk : adoptieDuomoeder.belemmeringen = [] ∧
    ({ adoptieDuomoeder with gelijkGeslacht := false } : Adoptieverzoek).belemmeringen = [.tekortVerzorgd] := by decide +kernel

/-- **Een trans vrouw adopteert het kind dat zij na haar wijziging met eigen zaad verwekte volgens de lichte maatstaf van art. 1:227 lid 4**, al is er geen onbekende donor (art. 1:28c lid 3).
Verwekte zij het de dag ervoor, of is het niet binnen de relatie geboren, dan moet het belang van het kind blijken. Ook met de lichte maatstaf gaat het niet door als de adoptie kennelijk niet
in zijn belang is. -/
theorem art1_28c_lid3_adoptie :
    let a : Adoptieverzoek := { adoptieDuomoeder with donorverklaring := false, geslachtGewijzigd := some 100, verwektMetEigenZaad := some 100 }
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

/-- **Tegenspraak van een ouder is een veto, tenzij een van de drie gronden van lid 2 er is.** Het belang van het kind weegt daar niet tegen op. -/
theorem art1_228_veto (a : Adoptieverzoek) (o : Ouderstandpunt) (h : o ∈ a.ouders) (t : o.spreektTegen = true) (g : o.magGepasseerd = false) : a.toewijsbaar = false := by
  have : a.ouders.any (fun o => o.spreektTegen && !o.magGepasseerd) = true := List.any_eq_true.2 ⟨o, h, by simp [t, g]⟩
  simp only [Adoptieverzoek.toewijsbaar, Adoptieverzoek.belemmeringen, Adoptieverzoek.voorwaarden, this]
  simp

/-- Art. 1:227 lid 5: zijn de voornamen onbekend, dan stelt de rechter ze vast; hij hoort dan ook het kind van twaalf of ouder. Lid 6: een minderjarige ouder kan zelf procederen. -/
@[artikel "1:227" 5]
def art1_227_lid5_kindHoren (voornamenOnbekend : Bool) (leeftijdKind : Nat) : Bool := voornamenOnbekend && decide (12 ≤ leeftijdKind)

/-- Lid 6: in adoptiezaken is de minderjarige ouder bekwaam. Hij kan het verzoek dus ook tegenspreken, maar de minderjarige moeder moet zelf zestien zijn voor het verzoek kan slagen. -/
@[artikel "1:227" 6]
def art1_227_lid6_bekwaam (_leeftijdOuder : Nat) : Bool := true

/-! ## Gevolgen (art. 1:229 en 1:230) -/

/-- Art. 1:229: de ouderbanden na adoptie. De oude banden vallen weg (lid 2), behalve die met de ouder wiens partner adopteert (lid 3). -/
@[artikel "1:229" 1, artikel "1:229" 2, artikel "1:229" 3]
def Stamboom.naAdoptie (s : Stamboom) (kind : Nat) (adoptanten : List Nat) (blijvendeOuder : Option Nat) : Stamboom :=
  s.filter (fun b => b.kind != kind || b.grond == .alleenBiologisch || some b.ouder == blijvendeOuder) ++ adoptanten.map (⟨·, kind, .adoptie⟩)

/-- **Na adoptie zijn oorspronkelijke ouders en broers geen familie meer, na stiefouderadoptie de achterblijvende ouder wel.** Kinderen 3 en 4 van 1 en 2; 3 wordt geadopteerd door 9. Met
een biologische band in de lijst blijft het huwelijksbeletsel "van nature" (art. 1:41) wel bestaan. -/
theorem art1_229_familie :
    let s : Stamboom := [⟨1, 3, .geboorte⟩, ⟨2, 3, .geboorte⟩, ⟨1, 4, .geboorte⟩, ⟨2, 4, .geboorte⟩]
    (s.naAdoptie 3 [9] none).verwantschap 3 4 = none ∧ (s.naAdoptie 3 [9] none).verwantschap 9 3 = some ⟨0, 1⟩ ∧
      (s.naAdoptie 3 [9] (some 2)).verwantschap 3 4 = some ⟨1, 1⟩ ∧ (s.naAdoptie 3 [9] (some 2)).verwantschap 1 3 = none := by decide +kernel

/-- Art. 1:229 lid 4: adoptiefouders zonder huwelijk of partnerschap krijgen het gezag samen. Lid 5: de rechter kan een bestaande omgang laten doorgaan met een ouder wiens band vervalt. -/
@[artikel "1:229" 4, artikel "1:229" 5]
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

/-- Lid 2, laatste zin: is de adoptant na het verzoek overleden, dan kan de adoptie toch worden uitgesproken, maar alleen in het geval van de eerste zin. Dat is hier gelezen als elk verzoek voor een
kind uit de relatie dat uiterlijk zes maanden na de geboorte is gedaan. -/
@[artikel "1:230" 2]
def art1_230_naOverlijden (geborenBinnenRelatie : Bool) (geboren verzoek : Dag) : Bool :=
  geborenBinnenRelatie && decide (verzoek ≤ Kalender.maandenLater geboren 6)

/-- Lid 3: een uitgesproken adoptie blijft in stand, ook als de voorwaarden achteraf niet vervuld waren. -/
@[artikel "1:230" 3]
def art1_230_lid3_blijft (uitgesproken _voorwaardenVervuld : Bool) : Bool := uitgesproken

/-! ## Herroeping (art. 1:231 en 1:232) -/

/-- Art. 1:231: alleen de geadopteerde kan herroeping vragen, van twee tot en met vijf jaar na zijn meerderjarigheid. -/
@[artikel "1:231" 1, artikel "1:231" 2]
def art1_231_herroepbaar (meerderjarigOp verzoek : Datum) (kennelijkBelang rechterOvertuigd : Bool) : Bool :=
  meerderjarigOp.leeftijdBereikt verzoek 2 && decide (verzoek.nr ≤ (meerderjarigOp.plusJaren 5).nr) && kennelijkBelang && rechterOvertuigd

/-- **Herroepen kan alleen tussen de twintigste en de drieëntwintigste verjaardag.** -/
theorem art1_231_venster :
    let m : Datum := ⟨2020, 2, 9⟩
    [(⟨2022, 2, 8⟩ : Datum), ⟨2022, 2, 9⟩, ⟨2025, 2, 9⟩, ⟨2025, 2, 10⟩].map (art1_231_herroepbaar m · true true) = [false, true, true, false] := by decide +kernel

/-- Art. 1:232: na de herroeping vervalt de adoptieband en herleeft de oude. Lid 3: vanaf gewijsde, zoals in art. 1:230. -/
@[artikel "1:232" 1, artikel "1:232" 2, artikel "1:232" 3]
def Stamboom.naHerroeping (na : Stamboom) (kind : Nat) (vervallen : Stamboom) : Stamboom :=
  na.filter (fun b => !(b.kind == kind && b.grond == .adoptie)) ++ vervallen

/-- **Na herroeping is de familie weer die van voor de adoptie.** -/
theorem art1_232_herleeft :
    let s : Stamboom := [⟨1, 3, .geboorte⟩, ⟨2, 3, .geboorte⟩, ⟨1, 4, .geboorte⟩]
    let na := (s.naAdoptie 3 [9] none).naHerroeping 3 (s.filter (·.kind == 3))
    na.verwantschap 3 4 = s.verwantschap 3 4 ∧ na.verwantschap 9 3 = none := by decide +kernel

vereist WetDonorgegevensKunstmatigeBevruchting art "1" voor Adoptieverzoek.belangVoldaan omdat "art. 1:227 lid 4: donorbevruchting met onbekende donor"

end Wetgeving.BurgerlijkWetboek
