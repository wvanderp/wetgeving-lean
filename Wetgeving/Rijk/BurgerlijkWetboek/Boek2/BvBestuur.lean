import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.BvVergadering
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvToezicht

/-!
# Burgerlijk Wetboek Boek 2, titel 5 afdeling 5: bestuur en commissarissen van een bv (art. 2:239–2:260)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Luidt een artikel hetzelfde als bij de nv, dan krijgt de definitie van titel 4 er een artikelnummer bij; elk lid is daarvoor apart vergeleken.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Besturen en vertegenwoordigen (art. 2:239–2:241) -/

/-- Een aanwijzing van een ander orgaan aan het bestuur van een bv (art. 2:239 lid 4). -/
@[artikel "2:239" 4]
structure AanwijzingAanBestuur where
  /-- De statuten bepalen dat het bestuur zich naar aanwijzingen van dit orgaan gedraagt. -/
  statutairVan : Option Vennootschapsorgaan
  door : Vennootschapsorgaan
  /-- Zij gaat over één concreet geval, zoals het ontslag van een werknemer. -/
  concreet : Bool := false
  /-- Zij is in strijd met het belang van de bv en haar onderneming. -/
  strijdMetBelang : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:239 lid 4: het bestuur moet de aanwijzing opvolgen. Zij komt van "een ander orgaan", dus niet van het bestuur zelf. Of zij concreet is, doet er niet toe. -/
@[artikel "2:239" 4]
def AanwijzingAanBestuur.opvolgen (a : AanwijzingAanBestuur) : Bool := a.statutairVan == some a.door && a.door.orgaan && a.door != .bestuur && !a.strijdMetBelang

-- Art. 2:239 lid 2, 5 en 6 luiden als art. 2:129 lid 2, 5 en 6. Lid 3 laat alleen goedkeuring door "een ander orgaan van de vennootschap" toe; art. 2:129 lid 3 zegt "een orgaan".
attribute [artikel "2:239" 2] meervoudigStemrecht
attribute [artikel "2:239" 5] richtsnoerGevolgd
attribute [artikel "2:239" 6] beslisserBijBelang

/-- Art. 2:239 lid 1, 3 en 4: een beperking van het bestuur in de statuten kan: goedkeuring door een ander orgaan, of aanwijzingen, ook als die verder gaan dan de algemene lijnen van het beleid. -/
@[artikel "2:239" 1, artikel "2:239" 3, artikel "2:239" 4]
def Bestuursbeperking.toegestaanBv : Bestuursbeperking → Bool
  | .goedkeuringVan o => (Bestuursbeperking.goedkeuringVan o).toegestaan && o != .bestuur
  | .aanwijzingenVan o _ => o.orgaan && o != .bestuur

/-- **De moeder kan het bestuur van haar dochter-bv zeggen wat het moet doen, tot op het niveau van één contract**, zolang dat de dochter niet schaadt. Bij een nv kunnen aanwijzingen alleen over de grote lijn gaan. De bank kan zo'n recht nergens krijgen. -/
theorem art2_239_moeder (c : Bool) : AanwijzingAanBestuur.opvolgen { statutairVan := some .algemeneVergadering, door := .algemeneVergadering, concreet := c } = true ∧ AanwijzingAanBestuur.opvolgen { statutairVan := some .algemeneVergadering, door := .algemeneVergadering, concreet := c, strijdMetBelang := true } = false ∧
    AanwijzingAanBestuur.opvolgen { statutairVan := none, door := .algemeneVergadering } = false ∧ AanwijzingAanBestuur.opvolgen { statutairVan := some .algemeneVergadering, door := .raadVanCommissarissen } = false ∧ AanwijzingAanBestuur.opvolgen { statutairVan := some .buitenstaander, door := .buitenstaander } = false ∧
    (Bestuursbeperking.aanwijzingenVan .algemeneVergadering false).toegestaanBv = true ∧ (Bestuursbeperking.aanwijzingenVan .algemeneVergadering false).toegestaan = false ∧ (Bestuursbeperking.aanwijzingenVan .buitenstaander true).toegestaanBv = false ∧ (Bestuursbeperking.goedkeuringVan .buitenstaander).toegestaanBv = false ∧
    (Bestuursbeperking.goedkeuringVan .raadVanCommissarissen).toegestaanBv = true ∧ (Bestuursbeperking.goedkeuringVan .bestuur).toegestaanBv = false ∧ (Bestuursbeperking.aanwijzingenVan .bestuur c).toegestaanBv = false ∧
    AanwijzingAanBestuur.opvolgen { statutairVan := some .bestuur, door := .bestuur } = false ∧ AanwijzingAanBestuur.opvolgen { statutairVan := some (.soortvergadering 1), door := .soortvergadering 2 } = false ∧ AanwijzingAanBestuur.opvolgen { statutairVan := some (.soortvergadering 1), door := .soortvergadering 1 } = true := by cases c <;> decide

/-- **De enige bestuurder van een bv zonder commissarissen die iets aan zichzelf wil verkopen, moet naar de aandeelhouders**, tenzij de statuten iets anders zeggen. -/
theorem art2_239_zelf (s : Bool) : beslisserBijBelang true [⟨true⟩] false false = .algemeneVergadering ∧ beslisserBijBelang true [⟨true⟩, ⟨false⟩] true s = .bestuur ∧ beslisserBijBelang true [⟨true⟩] true s = .raadVanCommissarissen ∧ beslisserBijBelang true [⟨true⟩] false true = .statutairAangewezen ∧
    meervoudigStemrecht 2 1 true = false ∧ meervoudigStemrecht 2 2 true = true ∧ richtsnoerGevolgd .aandeelhouder = false := by cases s <;> decide

-- Art. 2:239a luidt als art. 2:129a; alleen staat in lid 3 "een bestuurder" waar de nv "een of meer bestuurders" zegt.
attribute [artikel "2:239a" 1] taakverdelingGeldig Bestuurstaak.aanUitvoerende
attribute [artikel "2:239a" 2] art2_129a_lid2_besluitMee
attribute [artikel "2:239a" 3] alleenBesluiten

-- Art. 2:240 en 2:241 luiden als art. 2:130 en 2:131.
attribute [artikel "2:240" 1, artikel "2:240" 2, artikel "2:240" 3, artikel "2:240" 4] Ondertekenaar.bindt
attribute [artikel "2:240" 1, artikel "2:240" 3] Ondertekenaar.bindtBinnenWet
attribute [artikel "2:241"] Bestuurderszaak.bijRechtbank Bestuurderszaak.bevoegdeRechter

/-- **Ook in een bv kan de directeur niet voorzitter van zijn eigen toezicht zijn**, en bindt hij de bv boven zijn interne grens. Zijn arbeidszaak komt niet bij de kantonrechter. -/
theorem art2_239a_directeur (d : Dag) : taakverdelingGeldig true 1 1 true [.overig] [.toezicht, .voorzitterschap] = true ∧ taakverdelingGeldig true 1 1 true [.voorzitterschap] [.toezicht] = false ∧ art2_129a_lid2_besluitMee .bezoldigingUitvoerenden = false ∧ alleenBesluiten false true false true = false ∧
    Ondertekenaar.bestuurder.bindt .bedragsgrens true true (some d) d = true ∧ Ondertekenaar.bestuurder.bindt (.samenMetAnder false) true false (some d) d = false ∧ Bestuurderszaak.ontbindingsverzoek.bijRechtbank = true ∧ (Bestuurderszaak.vordering (some 2500000)).bijRechtbank = false := by
  simp [Ondertekenaar.bindt, art2_6_tegenwerpelijk, taakverdelingGeldig, Bestuurstaak.aanUitvoerende, art2_129a_lid2_besluitMee, alleenBesluiten, Bestuurderszaak.bijRechtbank]

/-! ## Benoemen, ontslaan en belonen (art. 2:242–2:245) -/

/-- Een statutaire regeling waarbij houders van een soort aandelen eigen bestuurders of commissarissen benoemen (art. 2:242 lid 1, 2:252 lid 1 en 2:253). -/
@[artikel "2:242" 1, artikel "2:252" 1, artikel "2:253"]
structure SoortBenoeming where
  /-- De soort of aanduiding die over deze zetel gaat, als nummer. -/
  soort : Nat := 0
  /-- Per aandeelhouder met stemrecht: over de benoeming van hoeveel leden hij kan meebeslissen. -/
  meebeslissen : List Nat
  /-- De regeling staat er vanaf de oprichting; anders is een besluit met deze stemming nodig (art. 2:228 lid 4, derde zin). -/
  vanafOprichting : Bool := true
  stemming : Stemming := { voor := 0, uitgebracht := 0 }
  deriving DecidableEq, Repr

/-- Art. 2:242 lid 1, 2:252 lid 1 en 2:253: de regeling mag: iedere aandeelhouder met stemrecht beslist mee over ten minste één lid, en zij kwam er met algemene stemmen van het hele kapitaal. -/
@[artikel "2:242" 1, artikel "2:252" 1, artikel "2:253"]
def SoortBenoeming.toegestaan (s : SoortBenoeming) : Bool := !s.meebeslissen.isEmpty && s.meebeslissen.all (1 ≤ ·) && (s.vanafOprichting || s.stemming.eenstemmigVoltallig)

/-- Art. 2:242 lid 1: wie een bestuurder benoemt: bij de oprichting de akte (`none`), onder het volledige structuurregime de raad van commissarissen (art. 2:272), en anders de algemene vergadering of de vergadering van een soort. Voor commissarissen:
`art2_252_benoemer`. -/
@[artikel "2:242" 1]
def art2_242_benoemer (bijOprichting raadBenoemt : Bool) (soort : Option SoortBenoeming) : Option Vennootschapsorgaan :=
  match soort.filter (·.toegestaan) with
  | some s => if bijOprichting || raadBenoemt then art2_132_benoemer bijOprichting raadBenoemt else some (.soortvergadering s.soort)
  | none => art2_132_benoemer bijOprichting raadBenoemt

/-- **Twee families met ieder hun eigen soort aandelen kunnen ieder een directeur kiezen, in een bv.** In een nv benoemt buiten het structuurregime altijd de hele vergadering. Niemand met een stem mag helemaal buitenspel staan. -/
theorem art2_242_families : art2_242_benoemer false false (some { meebeslissen := [1, 1] }) = some .soortvergadering ∧ art2_132_benoemer false false = some .algemeneVergadering ∧ art2_242_benoemer false false (some { meebeslissen := [2, 0] }) = some .algemeneVergadering ∧
    art2_242_benoemer false true (some { meebeslissen := [1, 1] }) = some .raadVanCommissarissen ∧ art2_242_benoemer true false (some { meebeslissen := [1, 1] }) = none ∧ art2_242_benoemer false false none = some .algemeneVergadering ∧ art2_242_benoemer false false (some { soort := 2, meebeslissen := [1, 1] }) = some (.soortvergadering 2) ∧ SoortBenoeming.toegestaan { meebeslissen := [] } = false ∧
    SoortBenoeming.toegestaan { meebeslissen := [1], vanafOprichting := false, stemming := { voor := 9, uitgebracht := 10, vertegenwoordigd := 100, geplaatst := 100 } } = false ∧ SoortBenoeming.toegestaan { meebeslissen := [1], vanafOprichting := false, stemming := { voor := 10, uitgebracht := 10, vertegenwoordigd := 100, geplaatst := 100 } } = true := by decide

-- Art. 2:242 lid 1, tweede zin: bij verdeelde taken zegt het besluit of iemand uitvoerend wordt, zoals art. 2:132 lid 1; niet als de raad van commissarissen volgens art. 2:272 benoemt (vierde zin).
attribute [artikel "2:242" 1] art2_132_soortBepaald

/-- Art. 2:242 lid 2 en 2:252 lid 1: de kandidaat is benoembaar: hij voldoet aan de eisen uit de statuten, of de vergadering zet ze opzij met een besluit zoals voor een statutenwijziging. Daar hoort bij dat elke
groep aan wier recht het besluit specifiek afbreuk doet, het goedkeurt, of dat de wijziging bij de toekenning was voorbehouden (art. 2:231 lid 4; dan ook `true`). -/
@[artikel "2:242" 2, artikel "2:252" 1]
def voldoetAanKwaliteitseisBv (voldoet : Bool) (terzijde : Statutenwijziging) (benadeeldeGroepen : List Bool := []) : Bool := voldoet || (terzijde.aangenomen && benadeeldeGroepen.all id)

/-- **Een diploma-eis opzij zetten kan bij een bv met een gewone meerderheid, bij een nv alleen met twee derde.** Tenzij de statuten van de bv zelf een zwaardere meerderheid voor wijziging vragen. -/
theorem art2_242_diploma : let s : Stemming := { voor := 6, uitgebracht := 10, kapitaalVoor := 60, vertegenwoordigd := 100, geplaatst := 100 }
    voldoetAanKwaliteitseisBv false { stemming := s } = true ∧ voldoetAanKwaliteitseis false s = false ∧
    voldoetAanKwaliteitseisBv false { stemming := s, beperking := some false } = false ∧ voldoetAanKwaliteitseisBv false { stemming := s } [true, false] = false ∧ voldoetAanKwaliteitseisBv false { stemming := s } [true] = true ∧
    voldoetAanKwaliteitseisBv true { stemming := { s with voor := 0 } } = true ∧
    art2_132_soortBepaald (art2_242_benoemer false false none) true none = false ∧
    art2_132_soortBepaald (art2_242_benoemer false true none) true none = true := by decide

-- Art. 2:242a en 2:252a luiden woordelijk als art. 2:132a en 2:142a; de grens van twee, vijf en het dubbele voorzitterschap gelden dus ook hier, en functies bij grote stichtingen (art. 2:297a) tellen mee.
attribute [artikel "2:242a" 1, artikel "2:242a" 2] art2_132a_kanBestuurder
attribute [artikel "2:252a" 1, artikel "2:252a" 2] art2_142a_kanCommissaris
attribute [artikel "2:242a" 2, artikel "2:252a" 2] Benoemingsfunctie.kanKrijgen fondsfuncties
attribute [artikel "2:242a" 3, artikel "2:252a" 3] besluitMetNietigBenoemde

/-- Art. 2:243: de benoeming uit een voordracht. Lid 1–3 en 5: dezelfde regels als art. 2:133, ook als een soort benoemt; lid 4: niet als de raad van commissarissen benoemt. -/
@[artikel "2:243" 1, artikel "2:243" 2, artikel "2:243" 3, artikel "2:243" 4, artikel "2:243" 5, artikel "2:252" 2]
def art2_243_benoemd (benoemer : Vennootschapsorgaan) (bindendInStatuten : Bool) (kandidatenPerPlaats : Nat) (besluit doorbreking : Stemming) : Bool :=
  art2_133_benoemd (bindendInStatuten && (benoemer == .algemeneVergadering || benoemer.isSoortvergadering)) kandidatenPerPlaats besluit doorbreking

/-- **Eén naam op de lijst is ook in een bv een gewonnen race**, ook als alleen de houders van één soort stemmen. Wie al drie toezichtfuncties heeft, kan geen directeur van een grote bv worden; een kleine bv mag iedereen nemen. -/
theorem art2_243_lijst : let tegen : Stemming := { voor := 1, uitgebracht := 10, geplaatst := 100 }; let weg : Stemming := { voor := 2, uitgebracht := 3, kapitaalVoor := 51, geplaatst := 100 }; let g : Jaarcijfers := ⟨30000000, 60000000, 300⟩; let f : Toezichtfunctie := {}
    art2_243_benoemd .soortvergadering true 1 tegen tegen = true ∧ art2_243_benoemd (.soortvergadering 2) true 1 tegen tegen = true ∧ art2_243_benoemd .algemeneVergadering true 1 tegen tegen = true ∧ art2_243_benoemd .algemeneVergadering true 1 tegen weg = false ∧ art2_243_benoemd .raadVanCommissarissen true 1 tegen tegen = false ∧ art2_243_benoemd .algemeneVergadering false 1 tegen tegen = false ∧
    art2_132a_kanBestuurder [g, g] [f, f, f] = false ∧ art2_132a_kanBestuurder [⟨1, 1, 1⟩] [f, f, f] = true ∧ art2_142a_kanCommissaris [g, g] [f, f, f, f, f] = false ∧ besluitMetNietigBenoemde true {} = .geldig := by decide

/-- Art. 2:244 lid 1: dit orgaan mag de bestuurder schorsen of ontslaan: wie benoemt; bij ontslag ook een ander orgaan van de vennootschap (art. 2:189a) dat de statuten daarvoor aanwijzen, maar niet als de raad van commissarissen volgens art. 2:272 benoemt; en het bestuur mag een uitvoerende bestuurder schorsen. -/
@[artikel "2:244" 1]
def art2_244_mag (door benoemer : Vennootschapsorgaan) (ontslag : Bool) (ookOntslagDoor : Option Vennootschapsorgaan) (raadBenoemtVolgens272 takenVerdeeld betrokkeneUitvoerend : Bool) : Bool :=
  art2_134_mag door benoemer ontslag takenVerdeeld betrokkeneUitvoerend || (ontslag && !raadBenoemtVolgens272 && ookOntslagDoor == some door && door.orgaan)

-- Art. 2:244 lid 2–4 luiden als art. 2:134 lid 2–4; art. 2:252 lid 4 is dezelfde invalregeling voor commissarissen, en art. 2:254 lid 2 verwijst naar art. 2:244 lid 2 en 3.
attribute [artikel "2:244" 2, artikel "2:254" 2] ontslagdrempelToegestaan
attribute [artikel "2:244" 3, artikel "2:254" 2] herstelArbeidsovereenkomstMogelijk
attribute [artikel "2:244" 4, artikel "2:252" 4] beletregeling

/-- **Een directeur die door één familie is gekozen, kan toch door iedereen samen worden ontslagen**, als de statuten van de bv dat zeggen. Schorsen kan de vergadering hem dan niet: de tekst noemt alleen ontslag. -/
theorem art2_244_ontslag : art2_244_mag .soortvergadering .soortvergadering true none false false false = true ∧ art2_244_mag .algemeneVergadering .soortvergadering true none false false false = false ∧ art2_244_mag .algemeneVergadering .soortvergadering true (some .algemeneVergadering) false false false = true ∧
    art2_244_mag .algemeneVergadering .soortvergadering false (some .algemeneVergadering) false false false = false ∧ art2_244_mag .algemeneVergadering .raadVanCommissarissen true (some .algemeneVergadering) true false false = false ∧ art2_244_mag .bestuur .algemeneVergadering false none false true true = true ∧
    art2_244_mag .buitenstaander .algemeneVergadering true (some .buitenstaander) false false false = false ∧ art2_244_mag (.soortvergadering 2) (.soortvergadering 1) true none false false false = false ∧ art2_244_mag (.soortvergadering 2) (.soortvergadering 1) true (some (.soortvergadering 2)) false false false = true ∧
    ontslagdrempelToegestaan 3 2 2 1 = true ∧ ontslagdrempelToegestaan 4 3 2 1 = false ∧ herstelArbeidsovereenkomstMogelijk true = false ∧ beletregeling false true = (false, true) := by decide

/-- Art. 2:245: het besluit over de beloning van een bestuurder is in orde: van de algemene vergadering, "Voor zover bij de statuten niet anders is
bepaald". De statuten kunnen dus ook een buitenstaander aanwijzen, anders dan bij de nv ("een ander orgaan", art. 2:135 lid 4). Een bank volgt art. 2:135
(lid 2); de tijdelijke afwijking van het beleid staat in art. 2:135a en geldt dus alleen op de beurs. Op een gereglementeerde markt gelden art. 2:135 lid 1, 4 en 9 (art. 2:187): dan is er een beleid nodig en moet het een orgaan zijn. -/
@[artikel "2:245" 1, artikel "2:245" 2]
def art2_245_inOrde (b : Beloningsbesluit) (bank : Bool) (n : Notering) : Bool :=
  if bank then b.inOrde && (n.beurs || b.grondslag != .tijdelijkeAfwijking)
  else if AanvullendNvArtikel.bezoldigingsbeleid.geldtVoorBv n then ({ b with aandelenregeling := none } : Beloningsbesluit).inOrde
  else b.door == b.aangewezen.getD .algemeneVergadering

vereist WetOpHetFinancieelToezicht art "1:1" voor art2_245_inOrde omdat "art. 2:245 lid 2 en 2:415: een vergunning voor het bedrijf van bank"

-- Art. 2:245 lid 2: voor een bank geldt het hele art. 2:135: het beleid, de ondernemingsraad, wie vaststelt, het aanpassen en terugvorderen van een bonus, en het herziene beleid.
attribute [artikel "2:245" 2] Beleidsvoorstel.vastgesteld Raadsstandpunt.teHoren Raadsstandpunt.magNaarVergadering Raadsstandpunt.besluitOnaangetast Radenveld.gezamenlijkStandpunt Raadsspreker.magToelichten bezoldigingsorgaan
  Beloningsbesluit.goedkeuring Beloningsdeel.uitbetaling Terugvorderaar.bevoegd art2_135_lid8_terug art6_203_terugvordering art6_205_verzuimgrond art2_135_lid9_herzienVoorgelegd

/-- **Een bank-bv die een bonus uitkeerde op verkeerde cijfers, kan het te veel betaalde terughalen**, en moet haar ondernemingsraad over het beleid horen. Afwijken van het beleid in een noodgeval kan alleen op de beurs. -/
theorem art2_245_bankbonus : art2_135_lid8_terug .bonus 100 60 = 40 ∧ Raadsstandpunt.magNaarVergadering { eigenRaad := true } = false ∧
    art2_245_inOrde { door := .algemeneVergadering, binnenBeleid := false, grondslag := .tijdelijkeAfwijking } true .geen = false ∧ art2_245_inOrde { door := .algemeneVergadering, binnenBeleid := false, grondslag := .tijdelijkeAfwijking } true .gereglementeerdeMarkt = true ∧
    art2_245_inOrde { door := .algemeneVergadering } true .geen = true := by decide

/-- **Een gewone bv kan haar directeur betalen wat de aandeelhouders willen, zonder beleid op papier.** Is de bv een bank, dan gelden de regels van de nv, en mag een ander orgaan geen aandelen weggeven zonder de vergadering. -/
theorem art2_245_bank : let b : Beloningsbesluit := { door := .algemeneVergadering, binnenBeleid := false }; let r : Beloningsbesluit := { door := .raadVanCommissarissen, aangewezen := some .raadVanCommissarissen, aandelenregeling := some {} }
    art2_245_inOrde b false .geen = true ∧ art2_245_inOrde b true .geen = false ∧
    art2_245_inOrde b false .gereglementeerdeMarkt = false ∧ art2_245_inOrde r false .gereglementeerdeMarkt = true ∧
    art2_245_inOrde { r with door := .buitenstaander, aangewezen := some .buitenstaander } false .geen = true ∧
    art2_245_inOrde { r with door := .buitenstaander, aangewezen := some .buitenstaander } false .gereglementeerdeMarkt = false ∧ art2_245_inOrde r false .geen = true ∧
    art2_245_inOrde r true .geen = false ∧ art2_245_inOrde { r with aangewezen := none } false .geen = false ∧
    art2_245_inOrde { r with door := .algemeneVergadering } false .geen = false := by decide

/-! ## Faillissement en aansprakelijkheid (art. 2:246–2:249) -/

-- Art. 2:246 en 2:247 luiden als art. 2:136 en 2:137.
attribute [artikel "2:246"] art2_136_magAangifte
attribute [artikel "2:247" 1, artikel "2:247" 2] Zelfhandeling.geldigheid
attribute [artikel "2:247" 1] Zelfhandeling.metZichzelf alleAandelenInGemeenschap
-- Art. 2:248 lid 1–9 luiden als art. 2:138 lid 1–9, en lid 10 verklaart art. 2:138 lid 10 van toepassing.
attribute [artikel "2:248" 1, artikel "2:248" 2, artikel "2:248" 6] Bestuursbeleid.aansprakelijk
attribute [artikel "2:248" 2] Bestuursbeleid.verzuim Cijferplicht.geschondenOp Cijferverzuim.telt
attribute [artikel "2:248" 3, artikel "2:248" 7] Aangesprokene.meeAansprakelijk
attribute [artikel "2:248" 1, artikel "2:248" 4, artikel "2:248" 6] art2_138_bedrag
attribute [artikel "2:248" 4] Matigingsgrond.voorAllen
attribute [artikel "2:248" 5] art2_138_lid5_staat
attribute [artikel "2:248" 6] art2_138_binnenDrieJaar
attribute [artikel "2:248" 8] art2_138_lid8_ookArt9
attribute [artikel "2:248" 9] Wegmaking.vernietigdVoor Wegmaking.vernietigdTegenDerde
attribute [artikel "2:248" 10] art2_138_lid10_verzoek

/-- Art. 2:249 en 2:260: deze bestuurder of commissaris van een bv is aansprakelijk voor een misleidend stuk, zoals bij de nv (art. 2:139 en
2:150), met twee verschillen. Tussentijdse cijfers en bestuursverslag tellen alleen "voor zover deze bekend zijn gemaakt", en een commissaris
staat alleen in voor "de openbaar gemaakte jaarrekening". Leeskeuze: "deze" slaat niet op de jaarrekening, zodat een bestuurder ook voor een niet
gepubliceerde jaarrekening instaat; andere lezing: op alle drie. -/
@[artikel "2:249", artikel "2:260"]
def Misleidendstuk.aansprakelijkBv (m : Misleidendstuk) (bekendgemaakt commissaris bewijstNietTeWijten : Bool) : Bool :=
  m.aansprakelijk commissaris bewijstNietTeWijten && (bekendgemaakt || (m == .jaarrekening && !commissaris))

/-- **Liet een bv haar misleidende jaarrekening alleen aan de bank zien, dan kan die de bestuurder aanspreken, maar niet de commissaris.** Voor een
bestuursverslag dat de deur niet uitging, staat bij een bv niemand in; bij een nv de bestuurder wel. -/
theorem art2_249_nietGepubliceerd (c : Bool) : Misleidendstuk.jaarrekening.aansprakelijkBv false false false = true ∧
    Misleidendstuk.jaarrekening.aansprakelijkBv false true false = false ∧ Misleidendstuk.jaarrekening.aansprakelijkBv true c false = true ∧
    Misleidendstuk.bestuursverslag.aansprakelijkBv false c false = false ∧ Misleidendstuk.bestuursverslag.aansprakelijkBv true false false = true ∧
    Misleidendstuk.bestuursverslag.aansprakelijk false false = true ∧ Misleidendstuk.jaarrekening.aansprakelijkBv true c true = false ∧
    (Misleidendstuk.tussentijdseCijfers true).aansprakelijkBv true true false = false := by cases c <;> decide

/-- **Een bv die haar jaarrekening nooit publiceerde en failliet gaat, sleept haar bestuurder mee.** Dat geldt ook als de aandeelhouders hem kwijting gaven. -/
theorem art2_248_nooitGepubliceerd (k : Bool) (v : Nat) : let b : Bestuursbeleid := { failliet := Datum.nr ⟨2026, 9, 1⟩, cijfers := [{ plicht := .publicatie (Datum.nr ⟨2024, 12, 31⟩) none none }] }
    b.verzuim = true ∧ b.aansprakelijk = true ∧ ({ b with belangrijkeOorzaak := some false } : Bestuursbeleid).aansprakelijk = false ∧ Aangesprokene.meeAansprakelijk { bestuurder := false, feitelijkBeleidsbepaler := true } = true ∧ art2_138_bedrag 1000 400 none none v k = 600 ∧ Matigingsgrond.tijdInFunctie.voorAllen = false ∧ art2_138_lid5_staat false = true ∧
    art2_138_binnenDrieJaar (Datum.nr ⟨2023, 8, 31⟩) (Datum.nr ⟨2026, 9, 1⟩) = false ∧
    art2_138_lid8_ookArt9 true true false false = true ∧ Wegmaking.vernietigdVoor {} true 300 200 = 200 ∧
    art2_138_lid10_verzoek true true true false false = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide, ?_, rfl, rfl, by decide +kernel, by decide, by decide, by decide⟩
  simp [art2_138_bedrag, VerdelingAansprakelijkheid.teVorderen]

/-- **Ook wie zijn bv verder netjes bestuurde, kan voor één dividend te veel betalen.** Zonder kennelijk onbehoorlijk bestuur is er geen aansprakelijkheid volgens art. 2:248, maar art. 2:216 lid 3 laat hem dan nog het tekort door die uitkering vergoeden. -/
theorem art2_248_en_216 (f : Dag) : Bestuursbeleid.aansprakelijk { failliet := f } = false ∧
    tekortVanBestuurder (.uitkering .geldOfGoed) 500 true true {} = 500 := ⟨rfl, by decide +kernel⟩

/-- **De enige aandeelhouder van een bv die met zichzelf handelt, zet het op papier**, of de curator kan het ongedaan maken. Zijn bestuur mag het faillissement niet zonder de vergadering aanvragen, tenzij de statuten het toelaten. -/
theorem art2_247_papier : Zelfhandeling.geldigheid { bezit := [{ houder := 1, aandelen := 100 }] } = .vernietigbaar ∧ Zelfhandeling.geldigheid { bezit := [{ houder := 1, aandelen := 100 }], schriftelijk := true } = .geldig ∧ Zelfhandeling.geldigheid { bezit := [{ houder := 1, aandelen := 100 }], gewoneBedrijfsuitoefening := true } = .geldig ∧
    art2_136_magAangifte false false = false ∧
    (Misleidendstuk.tussentijdseCijfers true).aansprakelijkBv true false false = true ∧
    (Misleidendstuk.tussentijdseCijfers true).aansprakelijkBv true true false = false ∧
    Misleidendstuk.jaarrekening.aansprakelijkBv true true false = true := by decide

/-! ## De raad van commissarissen (art. 2:250–2:259) -/

-- Art. 2:250 lid 1–5 en 2:251 luiden als art. 2:140 lid 1–5 en 2:141; art. 2:252 lid 3 als art. 2:142 lid 3; art. 2:259 als art. 2:149.
attribute [artikel "2:250" 1] art2_140_raad
attribute [artikel "2:250" 2, artikel "2:250" 3] Toezichttaak.vanRaad
attribute [artikel "2:250" 2] richtsnoerGevolgd
attribute [artikel "2:250" 4] meervoudigStemrecht
attribute [artikel "2:250" 5] beslisserBijBelang
attribute [artikel "2:251" 1, artikel "2:251" 2] art2_141_geinformeerd
attribute [artikel "2:252" 3] art2_142_lid3_volledig
attribute [artikel "2:259"] art2_149_commissaris Bestuurderszaak.bijRechtbank Bestuurderszaak.bevoegdeRechter

/-- Art. 2:253: anderen dan de algemene vergadering of een soort mogen zoveel commissarissen benoemen: hooguit een derde, volgens de statuten, en niet onder het structuurregime. Wat een soort benoemt, telt niet als "anderen", maar iedere aandeelhouder met stemrecht houdt invloed
op ten minste één zetel. -/
@[artikel "2:253"]
def art2_253_magAnderBenoemen (inStatuten : Bool) (doorAnderen totaal : Nat) (structuurregime : Bool) (invloed : SoortBenoeming) : Bool := art2_143_magAnderBenoemen inStatuten doorAnderen totaal structuurregime && invloed.toegestaan

/-- Art. 2:252 lid 1 en 2:253: wie de commissaris op deze zetel benoemt: bij de oprichting de akte (`none`); onder het structuurregime de algemene vergadering, op voordracht van de raad (art. 2:268 lid 4; kiest zij niet en wijst zij ook niet af, dan benoemt de raad volgens lid 9, zie
`VoordrachtStructuur.benoemdDoor`); en anders wie de statuten deze zetel geldig
gaven (`ander`, hooguit een derde), een soort, of de algemene vergadering. -/
@[artikel "2:252" 1, artikel "2:253"]
def art2_252_benoemer (bijOprichting structuurregime : Bool) (soort : Option SoortBenoeming) (ander : Option Vennootschapsorgaan) (doorAnderen totaal : Nat) (invloed : SoortBenoeming) : Option Vennootschapsorgaan :=
  if bijOprichting then none
  else if structuurregime then some .algemeneVergadering
  else if decide (1 ≤ doorAnderen) && art2_253_magAnderBenoemen ander.isSome doorAnderen totaal structuurregime invloed then ander
  else match soort.filter (·.toegestaan) with
    | some s => some (.soortvergadering s.soort)
    | none => some .algemeneVergadering

/-- Art. 2:254 lid 1: dit orgaan mag een commissaris schorsen of ontslaan: wie hem benoemde, en bij ontslag ook de algemene vergadering als de statuten dat bepalen. Onder het structuurregime (art. 2:271 en 2:271a) niet. -/
@[artikel "2:254" 1]
def art2_254_mag (door benoemer : Vennootschapsorgaan) (ontslag statutenVergaderingOntslaat structuurregime : Bool) : Bool :=
  !structuurregime && (door == benoemer || (ontslag && statutenVergaderingOntslaat && door == .algemeneVergadering))

/-- Art. 2:254 lid 1 met 2:252 en 2:253: wie de commissaris op deze zetel nu mag schorsen of ontslaan: "degene die bevoegd is tot benoeming", dus wie nu een opvolger zou benoemen, ook als hij in de akte van oprichting is aangewezen. -/
@[artikel "2:254" 1]
def art2_254_magZetel (door : Vennootschapsorgaan) (ontslag statutenVergaderingOntslaat structuurregime : Bool) (soort : Option SoortBenoeming) (ander : Option Vennootschapsorgaan) (doorAnderen totaal : Nat) (invloed : SoortBenoeming) : Bool :=
  (art2_252_benoemer false structuurregime soort ander doorAnderen totaal invloed).any (art2_254_mag door · ontslag statutenVergaderingOntslaat structuurregime)

/-- **Ook onder het structuurregime kiezen in beginsel de aandeelhouders de commissarissen, niet de raad zelf**: de raad draagt voor, en benoemt pas als zij niet kiezen en ook niet afwijzen. Daarbuiten kan een familie of een bank een zetel hebben, en wie de zetel heeft, kan ook ontslaan. -/
theorem art2_252_wieBenoemt : let i : SoortBenoeming := { meebeslissen := [1, 1] }; let a : SoortBenoeming := { i with soort := 1 }
    art2_252_benoemer false true (some a) none 0 3 i = some .algemeneVergadering ∧ art2_242_benoemer false true (some a) = some .raadVanCommissarissen ∧ art2_252_benoemer false false (some a) none 0 3 i = some (.soortvergadering 1) ∧
    art2_252_benoemer false false none (some .buitenstaander) 1 3 i = some .buitenstaander ∧ art2_252_benoemer false false none (some .buitenstaander) 2 3 i = some .algemeneVergadering ∧ art2_252_benoemer true false (some a) none 0 3 i = none ∧ art2_252_benoemer false false none none 0 3 i = some .algemeneVergadering ∧
    art2_252_benoemer false true none (some .buitenstaander) 1 3 i = some .algemeneVergadering ∧
    art2_252_benoemer false false none (some .buitenstaander) 0 3 i = some .algemeneVergadering ∧ art2_254_magZetel .buitenstaander true false false none (some .buitenstaander) 1 3 i = true ∧
    art2_254_magZetel (.soortvergadering 1) true false false (some a) none 0 3 i = true ∧ art2_254_magZetel (.soortvergadering 2) true false false (some a) none 0 3 i = false ∧ art2_254_magZetel .algemeneVergadering true false false (some a) none 0 3 i = false ∧
    art2_254_magZetel .algemeneVergadering true true false (some a) none 0 3 i = true ∧ art2_254_magZetel .algemeneVergadering true true true none none 0 3 i = false := by decide

/-- Art. 2:255: alleen de algemene vergadering kent commissarissen een beloning toe. -/
@[artikel "2:255"]
def art2_255_magBezoldigen (door : Vennootschapsorgaan) : Bool := door == .algemeneVergadering

-- Art. 2:257 lid 1 luidt als art. 2:147 lid 1.
attribute [artikel "2:257" 1] art2_147_magSchorsen

/-- Art. 2:257 lid 2: deze vergadering kan een schorsing door de raad opheffen: "de vergadering van aandeelhouders die bevoegd is tot benoeming": wie nu een bestuurder zou benoemen, van alle houders of van een soort. Dat de geschorste bij de oprichting
in de akte is benoemd, maakt niet uit. -/
@[artikel "2:257" 2]
def art2_257_heftOp (door : Vennootschapsorgaan) (raadBenoemt : Bool) (soort : Option SoortBenoeming) : Bool :=
  art2_242_benoemer false raadBenoemt soort == some door && (door == .algemeneVergadering || door.isSoortvergadering)

/-- **Sturen de commissarissen de directeur van familie A naar huis, dan kan alleen familie A hem terughalen**, niet familie B en niet alle houders samen. Bij een nv doet dat altijd de hele vergadering. Onder het structuurregime kan niemand het. -/
theorem art2_257_terughalen : let a : Option SoortBenoeming := some { soort := 1, meebeslissen := [1, 1] }
    art2_257_heftOp (.soortvergadering 1) false a = true ∧ art2_257_heftOp (.soortvergadering 2) false a = false ∧ art2_257_heftOp .algemeneVergadering false a = false ∧ art2_257_heftOp .algemeneVergadering false none = true ∧ art2_257_heftOp .algemeneVergadering true a = false ∧
    art2_257_heftOp .raadVanCommissarissen true none = false ∧ art2_147_vergaderingHeftOp (art2_132_benoemer false false == some .raadVanCommissarissen) = true ∧ art2_147_magSchorsen (art2_140_raad true false true 1) false = true ∧ art2_147_magSchorsen (art2_140_raad true true true 1) false = false := by decide

/-- **De bank mag hooguit een derde van de commissarissen kiezen, en wie stemrecht heeft nooit nul.** Een commissaris van één soort kan door allen worden ontslagen als de statuten dat zeggen. Zijn eigen loon bepaalt hij niet. -/
theorem art2_253_derde : let i : SoortBenoeming := { meebeslissen := [1, 1] }
    art2_253_magAnderBenoemen true 1 3 false i = true ∧ art2_253_magAnderBenoemen true 2 5 false i = false ∧ art2_253_magAnderBenoemen true 1 3 true i = false ∧ art2_253_magAnderBenoemen true 1 3 false { meebeslissen := [1, 0] } = false ∧
    art2_254_mag .soortvergadering .soortvergadering true false false = true ∧ art2_254_mag .algemeneVergadering .soortvergadering true false false = false ∧ art2_254_mag .algemeneVergadering .soortvergadering true true false = true ∧ art2_254_mag .algemeneVergadering .soortvergadering false true false = false ∧
    art2_254_mag .bestuur .soortvergadering true true false = false ∧ art2_254_mag .algemeneVergadering .algemeneVergadering true true true = false ∧ art2_255_magBezoldigen .raadVanCommissarissen = false ∧ art2_255_magBezoldigen .algemeneVergadering = true ∧
    art2_142_lid3_volledig { aandelenbedrag := false } [] true false false = false := by decide

/-- **Een commissaris van een bv kan bij een faillissement voor het tekort opdraaien, tenzij hij beide verweren bewijst.** Het bestuur moet hem elk jaar schriftelijk informeren, en in faillissement staat hij voor zijn toezicht in zoals een bestuurder. -/
theorem art2_259_stukken : let d := Datum.nr ⟨2025, 6, 1⟩; let slecht : Bestuursbeleid := { failliet := d, kennelijkOnbehoorlijk := some (d - 1), belangrijkeOorzaak := some true }
    let sinds := Datum.nr ⟨2020, 1, 1⟩
    art2_141_geinformeerd true sinds [{ dag := d }] (Datum.nr ⟨2026, 6, 2⟩) = false ∧
    art2_141_geinformeerd true sinds [{ dag := d }] (Datum.nr ⟨2026, 6, 1⟩) = true ∧
    art2_149_commissaris slecht false true false {} = (true, true) ∧
    art2_149_commissaris slecht true false false { nietTeWijten := true, nietNalatig := true } = (false, false) ∧ (art2_149_commissaris slecht true false false { nietTeWijten := true }).2 = true ∧ (art2_149_commissaris slecht true false false { nietNalatig := true }).2 = true ∧
    Toezichttaak.advies.vanRaad = true ∧ (Toezichttaak.andere false).vanRaad = false := by decide +kernel

end Wetgeving.BurgerlijkWetboek
