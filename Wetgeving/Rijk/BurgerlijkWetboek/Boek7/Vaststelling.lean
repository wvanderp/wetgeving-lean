import Basis.Kalender
import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Besluitvorming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Evenredig
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtshandelingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verjaring
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Ontbinding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Verbintenissen

/-!
# Burgerlijk Wetboek Boek 7, titel 15: vaststellingsovereenkomst (art. 7:900–7:910)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Afdeling 1 (art. 7:900–7:906) gaat over de vaststelling zelf. Afdeling 2 (art. 7:907–7:910) gaat over de overeenkomst tot vergoeding van schade door een gebeurtenis of gelijksoortige gebeurtenissen, die bij verbindendverklaring werkt als een vaststelling.

Koppelingen.
- Art. 7:901 lid 1 en art. 7:904 lid 1: de totstandkoming volgt de Boek 3-regels voor rechtshandelingen (`Rechtshandeling.geldigheid`, `Gebrek`). Het vernietigbare gevolg van 7:904 lid 1 is een gebrek van deze titel (`art7_904_lid1_gebrek`, `Gebrek.anders`), omdat art. 3:44 en art. 6:228 het niet noemen.
- Art. 7:902: strijd met de goede zeden of de openbare orde is nietig (art. 3:40 lid 1, `Gebrek.goedeZedenOfOpenbareOrde`), ook binnen de uitzondering op dwingend recht. Buiten die uitzondering geldt het gevolg van art. 3:40 lid 2 en 3 (`Wetsstrijd.gevolg`).
- Art. 7:905: de ontbindingswijzen van Boek 6 (`Ontbindingswijze`, art. 6:267).
- Art. 7:906 lid 3: art. 2:15 via `Besluitgebreken`.
- Art. 7:907 lid 5: de verjaringstermijn van Boek 3 (`Verjaringstermijn`, art. 3:319).
- Art. 7:908 lid 5: art. 3:44 lid 3 (`Gebrek.bedrog`) en art. 6:228 (`Gebrek.dwaling`).
- Art. 7:909 lid 5 en art. 7:910 lid 2: de evenredige verdeling van Boek 3 (`evenredig`, `evenredig_nietMeer`).
- Art. 7:910 lid 1: art. 6:14 (`art6_14_bijdrageNaAfstand`), bij de hoofdelijkheid van art. 6:6 (`VerdelingAansprakelijkheid`). De tekst noemt alleen art. 6:14, niet 6:7 of 6:9.
- Art. 7:908 lid 2: art. 1017 lid 3 Rv (de aankondiging van de beschikking). Die dag is invoer; de koppeling staat bij `vereist`.

Bedragen in centen; dagen zijn hele dagnummers zoals in Boek 3. Open normen ("redelijk", "duidelijk voordeliger", "voldoende middelen", "onaanvaardbaar", "aannemelijk") zijn invoer. Een lid zonder regel heeft een docstring met de reden.

Leeskeuzes, op één plek:
- Art. 7:901 lid 1: welke Boek 3-handeling de beoogde rechtstoestand tot stand brengt, is invoer (`beoogd`). De gebreken van die handeling en die van de vaststelling tellen allebei.
- Art. 7:903: "inmiddels verkregen" betekent verkregen vóór de dag van de vaststelling. Op die dag zelf telt het niet mee. Andere lezing: de dag zelf telt mee.
- Art. 7:906 lid 3: alleen een besluit dat om strijd met redelijkheid en billijkheid vernietigbaar is, valt buiten lid 2. Een besluit dat om een andere reden nietig is, niet, want de tekst zegt "vernietigbaar is". Andere lezing: ook dat valt erbuiten.
- Art. 7:906 lid 1 en 4: "geen" is het geval waarin het verzet van lid 4 de analogie uitschakelt. Lid 4 geldt voor lid 1 en lid 2 samen.
- Art. 7:907 lid 1: "kan … worden verklaard" is het oordeel van de rechter. Lid 3 noemt de gronden die hem verplichten af te wijzen; de rest van het oordeel is niet gemodelleerd.
- Art. 7:907 lid 5, onder b: de termijn "is verstreken nadat een gerechtigde … een mededeling heeft gedaan". Lean telt de dag waarop de termijn verstrijkt, en alleen als er binnen die termijn een mededeling was. Andere lezing: de termijn telt ook zonder mededeling.
- Art. 7:907 lid 5 met 3:319 lid 2: de nieuwe termijn van twee jaar maakt de verjaring nooit vroeger dan zij zonder stuiting was geweest. Andere lezing: 7:907 lid 5 gaat als bijzondere regel voor.
- Art. 7:907 lid 5 en 6: een termijn die "met de aanvang van de dag, volgende op" een dag begint, eindigt op dezelfde datum een aantal maanden of jaren later, zoals overal in Boek 3. Andere lezing: tellen vanaf die volgende dag; dat scheelt soms een dag aan het eind van een maand.
- Art. 7:907 lid 6: de laatste dag is de bekendheidsdag plus het aantal maanden; een aanspraak op die dag, of eerder, is op tijd.
- Art. 7:907 lid 8: de dag van het verzoek telt mee (`verzoekOp ≤ op`), want de tekst zegt "gedurende de tijd dat het verzoek in behandeling is"; de dag van onherroepelijkheid telt niet mee. Andere lezing: de dag van het verzoek telt niet mee, want de behandeling begint pas de dag erna.
- Art. 7:908 lid 2: de mededeling telt vanaf de dag van de aankondiging tot en met de laatste dag van de termijn. Andere lezing: ook een eerdere mededeling telt. De termijn moet ten minste drie maanden na de aankondiging eindigen.
- Art. 7:908 lid 3: de termijn van ten minste zes maanden loopt vanaf de dag dat de partij hem stelt (`gesteldOp`). Andere lezing: vanaf de bekendheid met de schade. Een mededeling op de dag waarop de schade bekend werd, telt. De mededeling van naam en woonplaats (derde zin) is een eigen plicht en geen voorwaarde voor de termijn.
- Art. 7:909 lid 5: het overgebleven bedrag is het vastgestelde bedrag min wat al is voldaan. De nog verschuldigde vergoedingen worden naar evenredigheid verminderd. Eis (samenhang): die vergoedingen samen met wat al is voldaan, zijn het totaal (`nadien.sum + alVoldaan = totaalVerschuldigd`); zonder die eis kan een vergoeding hoger uitkomen (`art7_909_lid5_geenStijging`). Bij een overschrijding geeft een afwijkende wijze van vermindering `none`: die staat in de overeenkomst. Opschorten kan al bij redelijke twijfel over het bedrag, dus ook vóór vaststaat dat het totaal te hoog is.
- Art. 7:910 lid 2: "na voldoening van de gerechtigden" is geen aparte voorwaarde voor het verzoek; de rechter toetst het bij de afwijzing (tweede zin). Andere lezing: eerst moeten alle gerechtigden zijn voldaan.
- Art. 7:910 lid 2: de twee gronden van de afwijzing gelden elk voor één soort verzoek: de eerste voor het gehele restant, de tweede voor een deel. Andere lezing: beide gelden voor elk verzoek.
- Art. 7:910 lid 1: het beding van art. 6:14 is de toezegging om de vordering te verminderen met de bijdrage. De overeenkomst wordt geacht die toezegging te bevatten.

Niet uitgewerkt:
- De gevolgen van de vaststelling voor de partijen en de gerechtigden (art. 7:900–7:906 en 7:908 lid 1, tweede deel). 7:908 lid 1 maakt de gerechtigde partij; wat dat voor hen betekent, is hier niet doorgerekend.
- De inhoud van een aanvulling of wijziging door de rechter (art. 7:907 lid 4), de deskundigen (art. 7:910 lid 2), en een afwijkende vermindering (art. 7:909 lid 5, tweede zin; `none`).
- De opzegging van art. 7:908 lid 4 (aankondiging in twee nieuwsbladen en de mededeling aan de stichting), de mededeling aan de bekende gerechtigden die daarna volgt (derde zin), en de mededeling van art. 7:908 lid 2 en 3 zelf: de dag van bereiking is invoer.
- De bedragen van de vergoedingen en de beoordeling van de hoogte (art. 7:907 lid 3, onder b).
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Afdeling 1: de vaststelling (art. 7:900–7:906) -/

/-! ### Wat een vaststellingsovereenkomst is (art. 7:900) -/

/-- Art. 7:900 lid 1: de vaststelling is "ter beëindiging of ter voorkoming van onzekerheid of geschil omtrent hetgeen tussen hen rechtens geldt". -/
@[artikel "7:900" 1]
inductive VaststellingDoel where
  /-- Ter beëindiging van onzekerheid of geschil. -/
  | beeindigen
  /-- Ter voorkoming van onzekerheid of geschil. -/
  | voorkomen
  deriving DecidableEq, Repr

/-- Art. 7:900 lid 1: een vaststelling, met wat de tekst erover vraagt. `bindenZich`: partijen binden zich jegens elkaar. `doel`: ter beëindiging of ter voorkoming (`none`: geen van beide). `omRechtens`: het gaat om wat tussen hen rechtens geldt. `bestemdVoorAfwijking`: de vaststelling is bestemd om ook te gelden voor zover de tevoren bestaande rechtstoestand mocht afwijken. -/
@[artikel "7:900" 1]
structure Vaststelling where
  bindenZich : Bool := false
  doel : Option VaststellingDoel := none
  omRechtens : Bool := false
  bestemdVoorAfwijking : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:900 lid 1: een vaststellingsovereenkomst is een vaststelling die aan alle vier de eisen voldoet. -/
@[artikel "7:900" 1]
def Vaststelling.isVaststellingsovereenkomst (v : Vaststelling) : Bool :=
  v.bindenZich && v.doel.isSome && v.omRechtens && v.bestemdVoorAfwijking

/-- **Een vaststellingsovereenkomst vraagt een binding, een doel, het gaan om wat rechtens geldt, en de bestemming voor afwijking. Ontbreekt één daarvan, dan is er geen vaststellingsovereenkomst.** -/
@[artikel "7:900" 1]
theorem art7_900_lid1_eisen :
    Vaststelling.isVaststellingsovereenkomst { bindenZich := true, doel := some .beeindigen, omRechtens := true, bestemdVoorAfwijking := true } = true ∧
    Vaststelling.isVaststellingsovereenkomst { bindenZich := true, doel := some .voorkomen, omRechtens := true, bestemdVoorAfwijking := true } = true ∧
    Vaststelling.isVaststellingsovereenkomst { bindenZich := true, doel := none, omRechtens := true, bestemdVoorAfwijking := true } = false ∧
    Vaststelling.isVaststellingsovereenkomst { bindenZich := false, doel := some .beeindigen, omRechtens := true, bestemdVoorAfwijking := true } = false ∧
    Vaststelling.isVaststellingsovereenkomst { bindenZich := true, doel := some .beeindigen, omRechtens := false, bestemdVoorAfwijking := true } = false ∧
    Vaststelling.isVaststellingsovereenkomst { bindenZich := true, doel := some .beeindigen, omRechtens := true, bestemdVoorAfwijking := false } = false := by
  decide

/-- Art. 7:900 lid 2: de vaststelling komt tot stand "krachtens een beslissing van partijen gezamenlijk" of "krachtens een aan één van hen of aan een derde opgedragen beslissing". -/
@[artikel "7:900" 2]
inductive Beslisser where
  /-- Een beslissing van partijen gezamenlijk. -/
  | gezamenlijk
  /-- Een beslissing die aan één van de partijen is opgedragen. -/
  | eenPartij
  /-- Een beslissing die aan een derde is opgedragen. -/
  | derde
  deriving DecidableEq, Repr

/-- Art. 7:900 lid 2: een beslissing is opgedragen als zij niet gezamenlijk is genomen. -/
@[artikel "7:900" 2]
def Beslisser.opgedragen : Beslisser → Bool
  | .gezamenlijk => false
  | .eenPartij => true
  | .derde => true

/-- **Een gezamenlijke beslissing is geen opgedragen beslissing; een beslissing aan één partij of aan een derde is het wel.** -/
@[artikel "7:900" 2]
theorem art7_900_lid2_opgedragen :
    Beslisser.gezamenlijk.opgedragen = false ∧ Beslisser.eenPartij.opgedragen = true ∧ Beslisser.derde.opgedragen = true := by
  decide

/-- Art. 7:900 lid 3: een bewijsovereenkomst staat met een vaststellingsovereenkomst gelijk "voor zover zij een uitsluiting van tegenbewijs meebrengt". Alleen dat deel wordt gelijkgesteld. -/
@[artikel "7:900" 3]
def art7_900_lid3_gelijkgesteld (bewijsovereenkomst uitsluitingTegenbewijs : Bool) : Bool :=
  bewijsovereenkomst && uitsluitingTegenbewijs

/-- **Een bewijsovereenkomst telt als vaststelling als zij tegenbewijs uitsluit; een bewijsovereenkomst die dat niet doet, telt niet.** -/
@[artikel "7:900" 3]
theorem art7_900_lid3_bewijs :
    art7_900_lid3_gelijkgesteld true true = true ∧ art7_900_lid3_gelijkgesteld true false = false ∧
    art7_900_lid3_gelijkgesteld false true = false := by
  decide

/-- Art. 7:900 lid 4: "Deze titel is niet van toepassing op de overeenkomst van arbitrage." -/
@[artikel "7:900" 4]
def art7_900_lid4_titelGeldt (arbitrage : Bool) : Bool := !arbitrage

/-- **De titel geldt niet voor een arbitrageovereenkomst, wel voor een andere vaststelling.** -/
@[artikel "7:900" 4]
theorem art7_900_lid4_arbitrage :
    art7_900_lid4_titelGeldt true = false ∧ art7_900_lid4_titelGeldt false = true := by
  decide

/-! ### De totstandkoming (art. 7:901) -/

/-- Art. 7:901 lid 1: de totstandkoming is "gebonden aan de vereisten waaraan moet worden voldaan om de met de beslissing beoogde rechtstoestand … tot stand te brengen". `beoogd`: de Boek 3-rechtshandeling die die rechtstoestand tot stand brengt (invoer; zijdigheid en omNiet bepalen de vereisten). Haar eigen gebreken, zoals een ontbrekende vorm, tellen mee, naast die van de vaststelling (`gebreken`, art. 3:33 e.v.). -/
@[artikel "7:901" 1, artikel "3:33"]
def art7_901_lid1_geldigheid (beoogd : Rechtshandeling) (gebreken : List Gebrek) : Geldigheid :=
  ({ beoogd with gebreken := beoogd.gebreken ++ gebreken }).geldigheid

/-- **De vaststelling is zo geldig als de beoogde handeling zou zijn: een onbekwaamheid maakt een meerzijdige handeling vernietigbaar en een eenzijdig ongerichte nietig, en een gebrek van wil maakt haar nietig. Mist de beoogde handeling haar vorm, dan is ook de vaststelling nietig.** -/
@[artikel "7:901" 1]
theorem art7_901_lid1_vereisten :
    art7_901_lid1_geldigheid { zijdigheid := .meerzijdig } [.onbekwaamheid] = .vernietigbaar ∧
    art7_901_lid1_geldigheid { zijdigheid := .eenzijdigOngericht } [.onbekwaamheid] = .nietig ∧
    art7_901_lid1_geldigheid { zijdigheid := .meerzijdig } [.geenWil] = .nietig ∧
    art7_901_lid1_geldigheid { zijdigheid := .meerzijdig } [.bedrog] = .vernietigbaar ∧
    art7_901_lid1_geldigheid { zijdigheid := .meerzijdig, gebreken := [.vorm none] } [] = .nietig ∧
    art7_901_lid1_geldigheid { zijdigheid := .meerzijdig } [] = .geldig := by
  decide

/-- Art. 7:901 lid 2: ieder van de partijen is jegens de ander verplicht te doen "hetgeen van haar zijde nodig is" om aan de vereisten te voldoen. `nodig`: er is van haar zijde iets nodig (invoer); `verricht`: zij heeft het gedaan. De verplichting is geschonden als het nodig was en niet is gedaan. Of die schending de gevolgen van Boek 6 heeft, is hier niet uitgewerkt. -/
@[artikel "7:901" 2]
def art7_901_lid2_geschonden (nodig verricht : Bool) : Bool := nodig && !verricht

/-- **Een partij die iets moet doen om de vaststelling tot stand te brengen, schendt de verplichting als zij het niet doet. Heeft zij het gedaan, of is er niets van haar nodig, dan schendt zij niets.** -/
@[artikel "7:901" 2]
theorem art7_901_lid2_schending :
    art7_901_lid2_geschonden true false = true ∧ art7_901_lid2_geschonden true true = false ∧
    art7_901_lid2_geschonden false false = false := by
  decide

/-- Art. 7:901 lid 3: voor zover aan een vereiste kan worden voldaan door een verklaring van partijen of een hunner, "wordt deze verklaring in de vaststellingsovereenkomst besloten geacht, tenzij uit de overeenkomst anders voortvloeit". `voldoetVerklaring`: een verklaring kan het vereiste vervullen (invoer). `anders`: uit de overeenkomst volgt anders. -/
@[artikel "7:901" 3]
def art7_901_lid3_besloten (voldoetVerklaring anders : Bool) : Bool := voldoetVerklaring && !anders

/-- **Een verklaring die een vereiste vervult, is in de vaststelling begrepen, tenzij de overeenkomst anders bepaalt. Een verklaring die het vereiste niet vervult, is niet begrepen.** -/
@[artikel "7:901" 3]
theorem art7_901_lid3_verklaring :
    art7_901_lid3_besloten true false = true ∧ art7_901_lid3_besloten true true = false ∧
    art7_901_lid3_besloten false false = false := by
  decide

/-! ### Dwingend recht en goede zeden (art. 7:902) -/

/-- Art. 7:902: een vaststelling "ter beëindiging van onzekerheid of geschil op vermogensrechtelijk gebied is ook geldig als zij in strijd mocht blijken met dwingend recht, tenzij zij tevens naar inhoud of strekking in strijd komt met de goede zeden of de openbare orde". `beeindigt`: de vaststelling is ter beëindiging, niet ter voorkoming. `vermogensrechtelijk` en `goedeZedenOrde`: feiten (invoer). `strijd`: de strijd met dwingend recht. Strijd met de goede zeden of de openbare orde is altijd nietig (art. 3:40 lid 1), ook binnen de uitzondering. Buiten die uitzondering geldt art. 3:40 lid 2 en 3, met de vaststelling als meerzijdige handeling (`Wetsstrijd.gevolg`). -/
@[artikel "7:902", artikel "3:40" 1, artikel "3:40" 2, artikel "3:40" 3]
def art7_902_gevolg (beeindigt vermogensrechtelijk goedeZedenOrde : Bool) (strijd : Wetsstrijd) : Geldigheid :=
  if goedeZedenOrde then Gebrek.goedeZedenOfOpenbareOrde.gevolg .meerzijdig
  else if beeindigt && vermogensrechtelijk then .geldig
  else strijd.gevolg .meerzijdig

/-- **Een vaststelling ter beëindiging op vermogensrechtelijk gebied blijft geldig ondanks dwingend recht, maar niet bij strijd met de goede zeden. Ter voorkoming, of buiten het vermogensrecht, is strijd met dwingend recht nietig, tenzij de wet zelf anders bepaalt.** -/
@[artikel "7:902"]
theorem art7_902_stel :
    art7_902_gevolg true true false {} = .geldig ∧
    art7_902_gevolg true true true {} = .nietig ∧
    art7_902_gevolg false true false {} = .nietig ∧
    art7_902_gevolg true false false {} = .nietig ∧
    art7_902_gevolg false true false { tastGeldigheidNietAan := true } = .geldig := by
  decide

/-- **Strijd met de goede zeden of de openbare orde is nietig, ook bij een vaststelling ter beëindiging op vermogensrechtelijk gebied, en ook als de dwingende bepaling de geldigheid niet wil aantasten (art. 3:40 lid 3). Zonder die strijd blijft de vaststelling geldig.** -/
@[artikel "7:902", artikel "3:40" 1]
theorem art7_902_goedeZeden :
    art7_902_gevolg true true true { tastGeldigheidNietAan := true } = .nietig ∧
    art7_902_gevolg false false true { tastGeldigheidNietAan := true } = .nietig ∧
    art7_902_gevolg true true false { tastGeldigheidNietAan := true } = .geldig := by
  decide

/-! ### Vaststelling van het verleden (art. 7:903) -/

/-- Art. 7:903: een vaststelling van wat in het verleden rechtens is geweest, "kan geen afbreuk doen aan inmiddels verkregen rechten van derden". `overHetVerleden`: de vaststelling gaat over wat rechtens was (invoer). `verkregenOp`: de dag waarop de derde het recht verkreeg (`none`: nooit). `vastgesteldOp`: de dag van de vaststelling. "Inmiddels" is hier: verkregen vóór die dag. Dan blokkeert art. 7:903 de afbreuk. -/
@[artikel "7:903"]
def art7_903_blokkeert (overHetVerleden : Bool) (verkregenOp : Option Dag) (vastgesteldOp : Dag) : Bool :=
  overHetVerleden && verkregenOp.any (fun v => decide (v < vastgesteldOp))

/-- **Een recht dat een derde vóór de vaststelling kreeg, blijft staan bij een vaststelling van het verleden. Kreeg hij het op de dag van de vaststelling of later, dan blokkeert art. 7:903 niets; een vaststelling van de toekomst valt er niet onder.** -/
@[artikel "7:903"]
theorem art7_903_stel :
    art7_903_blokkeert true (some 5) 10 = true ∧
    art7_903_blokkeert true (some 10) 10 = false ∧
    art7_903_blokkeert true (some 11) 10 = false ∧
    art7_903_blokkeert true none 10 = false ∧
    art7_903_blokkeert false (some 5) 10 = false := by
  decide

/-! ### Gebondenheid aan andermans beslissing (art. 7:904) -/

/-- Art. 7:904 lid 1: is gebondenheid aan een beslissing van een partij of van een derde, "in verband met inhoud of wijze van totstandkoming daarvan", naar redelijkheid en billijkheid onaanvaardbaar, dan is die beslissing vernietigbaar. `onaanvaardbaar`: die open norm (invoer). Een gezamenlijke beslissing valt er niet onder. -/
@[artikel "7:904" 1]
def art7_904_lid1_vernietigbaar (b : Beslisser) (onaanvaardbaar : Bool) : Bool :=
  b.opgedragen && onaanvaardbaar

/-- Het gebrek van art. 7:904 lid 1. Art. 3:44 en art. 6:228 noemen het niet, dus is het een gebrek uit een andere wet (`Gebrek.anders`); Boek 3 telt het als vernietigbaar. -/
@[artikel "7:904" 1]
def art7_904_lid1_gebrek : Gebrek := .anders .vernietigbaar

/-- **Een beslissing van een partij of een derde is vernietigbaar als de gebondenheid onaanvaardbaar is; een gezamenlijke beslissing niet. Het gebrek telt in Boek 3 als vernietigbaar.** -/
@[artikel "7:904" 1]
theorem art7_904_lid1_stel :
    art7_904_lid1_vernietigbaar .eenPartij true = true ∧
    art7_904_lid1_vernietigbaar .derde true = true ∧
    art7_904_lid1_vernietigbaar .gezamenlijk true = false ∧
    art7_904_lid1_vernietigbaar .derde false = false ∧
    ({ zijdigheid := .meerzijdig, gebreken := [art7_904_lid1_gebrek] } : Rechtshandeling).geldigheid = .vernietigbaar := by
  decide

/-- Art. 7:904 lid 2: wordt de beslissing van een partij of een derde vernietigd, blijkt zij nietig, of wordt zij niet binnen een redelijke termijn verkregen, dan kan de rechter een beslissing geven, "tenzij uit de overeenkomst of de aard van de beslissing voortvloeit dat zij op andere wijze moet worden vervangen" (`anders`). -/
@[artikel "7:904" 2]
def art7_904_lid2_rechter (b : Beslisser) (vernietigd nietig nietOpTijd anders : Bool) : Bool :=
  b.opgedragen && (vernietigd || nietig || nietOpTijd) && !anders

/-- **De rechter vervangt een vernietigde, nietige of te late beslissing van een partij of derde, tenzij de overeenkomst of de aard van de beslissing iets anders vraagt. Een gezamenlijke beslissing valt er niet onder.** -/
@[artikel "7:904" 2]
theorem art7_904_lid2_stel :
    art7_904_lid2_rechter .eenPartij true false false false = true ∧
    art7_904_lid2_rechter .derde false false true false = true ∧
    art7_904_lid2_rechter .derde false true false false = true ∧
    art7_904_lid2_rechter .derde false false true true = false ∧
    art7_904_lid2_rechter .gezamenlijk true false false false = false ∧
    art7_904_lid2_rechter .derde false false false false = false := by
  decide

/-! ### Ontbinding van een vaststelling (art. 7:905) -/

/-- Art. 7:905: "zou" de ontbinding een reeds tot stand gekomen beslissing "treffen" die aan een partij of een derde is opgedragen? `totStandGekomen`: de beslissing is er al; `treft`: de (gedeeltelijke) ontbinding raakt die beslissing (invoer). -/
@[artikel "7:905"]
def art7_905_raakt (b : Beslisser) (totStandGekomen treft : Bool) : Bool :=
  b.opgedragen && totStandGekomen && treft

/-- Art. 7:905: die ontbinding "kan niet door een eenzijdige verklaring geschieden". Van de wijzen van Boek 6 (`Ontbindingswijze`, art. 6:267) blijft alleen de uitspraak van de rechter over. -/
@[artikel "7:905", artikel "6:267"]
def art7_905_wijzeToegestaan (b : Beslisser) (totStandGekomen treft : Bool) (wijze : Ontbindingswijze) : Bool :=
  !art7_905_raakt b totStandGekomen treft || (match wijze with
    | .uitspraak _ => true
    | _ => false)

/-- Art. 7:905: de rechter "kan haar afwijzen op de grond dat degene die haar vordert, voldoende middelen heeft om van de wederpartij opheffing van of vergoeding voor de tekortkoming te verkrijgen". `middelenVoldoende`: die open norm (invoer). -/
@[artikel "7:905"]
def art7_905_rechterMagAfwijzen (b : Beslisser) (totStandGekomen treft middelenVoldoende : Bool) : Bool :=
  art7_905_raakt b totStandGekomen treft && middelenVoldoende

/-- **Raakt de ontbinding een opgedragen beslissing die er al is, dan kan zij niet eenzijdig; de rechter mag haar afwijzen als de eiser andere middelen heeft. Raakt zij niets, dan geldt niets van dit alles.** -/
@[artikel "7:905"]
theorem art7_905_stel :
    art7_905_wijzeToegestaan .eenPartij true true (.verklaring .schriftelijk { bereikt := some 1, zouBereikt := 1 }) = false ∧
    art7_905_wijzeToegestaan .derde true true (.verklaring .schriftelijk { bereikt := some 1, zouBereikt := 1 }) = false ∧
    art7_905_wijzeToegestaan .eenPartij true true (.uitspraak 3) = true ∧
    art7_905_wijzeToegestaan .gezamenlijk true true (.verklaring .schriftelijk { bereikt := some 1, zouBereikt := 1 }) = true ∧
    art7_905_wijzeToegestaan .derde false true (.verklaring .schriftelijk { bereikt := some 1, zouBereikt := 1 }) = true ∧
    art7_905_wijzeToegestaan .derde true false (.verklaring .schriftelijk { bereikt := some 1, zouBereikt := 1 }) = true ∧
    art7_905_rechterMagAfwijzen .derde true false true = false ∧
    art7_905_rechterMagAfwijzen .derde true true true = true ∧
    art7_905_rechterMagAfwijzen .derde true true false = false ∧
    art7_905_rechterMagAfwijzen .gezamenlijk true true true = false := by
  decide

/-! ### Analogie buiten de overeenkomst (art. 7:906) -/

/-- Waar de rechtsgrond van de vaststelling ligt: in een overeenkomst, of elders. -/
inductive Rechtsgrond where
  | overeenkomst
  | elders
  deriving DecidableEq, Repr

/-- Hoe de bepalingen van deze titel gelden (art. 7:906 lid 1 en 4): rechtstreeks, overeenkomstig, of niet. -/
inductive Toepassingswijze where
  | rechtstreeks
  | overeenkomstig
  | geen
  deriving DecidableEq, Repr

/-- Art. 7:906 lid 1, met lid 4: vindt de vaststelling haar rechtsgrond elders, dan gelden de bepalingen van deze titel "overeenkomstig", tenzij "de strekking van de betrokken bepaling in verband met de aard van de rechtsverhouding zich tegen de overeenkomstige toepassing verzet" (`strekkingVerzet`, invoer). -/
@[artikel "7:906" 1, artikel "7:906" 4]
def art7_906_lid1_wijze (g : Rechtsgrond) (strekkingVerzet : Bool) : Toepassingswijze :=
  match g with
  | .overeenkomst => .rechtstreeks
  | .elders => if strekkingVerzet then .geen else .overeenkomstig

/-- Art. 7:906 lid 3: lid 2 geldt niet bij een besluit van een orgaan van een rechtspersoon "indien dit besluit krachtens artikel 15 van Boek 2 bij strijd met redelijkheid en billijkheid vernietigbaar is". `orgaanBesluit`: het besluit, als het een orgaanbesluit is (`none`: dat is het niet). Het gebrek is hier dat het gedrag niet redelijk en billijk was, en het besluit daardoor vernietigbaar is (`Besluitgebreken`). Een nietig besluit telt niet mee. -/
@[artikel "7:906" 3, artikel "2:15" 1]
def art7_906_lid3_uitzondering (orgaanBesluit : Option Besluitgebreken) : Bool :=
  orgaanBesluit.any fun b => !b.gedragRedelijkEnBillijk && b.geldigheid == .vernietigbaar

/-- Art. 7:906 lid 2: art. 7:904 geldt overeenkomstig "wanneer aan een der partijen bij een rechtsverhouding of aan een derde de bevoegdheid is gegeven de regeling van de verhouding aan te vullen of te wijzigen". `bevoegd`: die bevoegdheid bestaat (invoer). Lid 2 geldt niet bij de uitzondering van lid 3, en niet als de strekking zich verzet (lid 4). -/
@[artikel "7:906" 2, artikel "7:906" 3, artikel "7:906" 4]
def art7_906_lid2_geldt (bevoegd : Bool) (orgaanBesluit : Option Besluitgebreken) (strekkingVerzet : Bool) : Bool :=
  bevoegd && !art7_906_lid3_uitzondering orgaanBesluit && !strekkingVerzet

/-- Art. 7:906 lid 2 met art. 7:904 lid 1: waar lid 2 geldt, is de aanvulling of wijziging vernietigbaar bij onaanvaardbare gebondenheid. -/
@[artikel "7:906" 2, artikel "7:904" 1]
def art7_906_lid2_vernietigbaar (b : Beslisser) (bevoegd : Bool) (orgaanBesluit : Option Besluitgebreken) (strekkingVerzet onaanvaardbaar : Bool) : Bool :=
  art7_906_lid2_geldt bevoegd orgaanBesluit strekkingVerzet && art7_904_lid1_vernietigbaar b onaanvaardbaar

/-- Art. 7:906 lid 2 met art. 7:904 lid 2: waar lid 2 geldt, kan de rechter een vernietigde, nietige of te late aanvulling of wijziging vervangen. -/
@[artikel "7:906" 2, artikel "7:904" 2]
def art7_906_lid2_rechter (b : Beslisser) (bevoegd : Bool) (orgaanBesluit : Option Besluitgebreken) (strekkingVerzet vernietigd nietig nietOpTijd anders : Bool) : Bool :=
  art7_906_lid2_geldt bevoegd orgaanBesluit strekkingVerzet && art7_904_lid2_rechter b vernietigd nietig nietOpTijd anders

/-- **Een vaststelling buiten de overeenkomst krijgt de titel overeenkomstig, tenzij de strekking zich verzet. Een orgaanbesluit dat om strijd met redelijkheid en billijkheid vernietigbaar is, valt uit lid 2; een nietig besluit niet. Waar lid 2 geldt, kan de rechter de regeling vernietigen en vervangen.** -/
@[artikel "7:906"]
theorem art7_906_stel :
    art7_906_lid1_wijze .overeenkomst true = .rechtstreeks ∧
    art7_906_lid1_wijze .elders false = .overeenkomstig ∧
    art7_906_lid1_wijze .elders true = .geen ∧
    art7_906_lid2_geldt true none false = true ∧
    art7_906_lid2_geldt true none true = false ∧
    art7_906_lid2_geldt true (some ({ gedragRedelijkEnBillijk := false } : Besluitgebreken)) false = false ∧
    art7_906_lid2_geldt true (some ({ gedragRedelijkEnBillijk := false, materieleStrijdMetWetOfStatuten := true } : Besluitgebreken)) false = true ∧
    art7_906_lid2_vernietigbaar .eenPartij true none false true = true ∧
    art7_906_lid2_vernietigbaar .gezamenlijk true none false true = false ∧ art7_906_lid2_vernietigbaar .eenPartij false none false true = false ∧
    art7_906_lid2_rechter .derde true none false true false false false = true ∧ art7_906_lid2_rechter .derde false none false true false false false = false := by
  decide

/-! ## Afdeling 2: de overeenkomst tot schadevergoeding (art. 7:907–7:910) -/

/-! ### Het verzoek tot verbindendverklaring (art. 7:907 lid 1) -/

/-- Art. 7:907 lid 1: een overeenkomst "strekkende tot vergoeding van schade die is veroorzaakt door een gebeurtenis of gelijksoortige gebeurtenissen", gesloten door stichtingen of verenigingen "met volledige rechtsbevoegdheid" en andere partijen die zich tot vergoeding hebben verbonden, kan op gezamenlijk verzoek verbindend worden verklaard, "mits de stichtingen of verenigingen de belangen van deze personen ingevolge hun statuten behartigen". De vijf feiten moeten er allemaal zijn. -/
@[artikel "7:907" 1]
def art7_907_lid1_verzoek (schadeDoorGebeurtenis stichtingVolledig andereVerbonden statutair gezamenlijk : Bool) : Bool :=
  schadeDoorGebeurtenis && stichtingVolledig && andereVerbonden && statutair && gezamenlijk

/-- Art. 7:907 lid 1, slot: "onder personen aan wie de schade is veroorzaakt worden mede begrepen personen die een vordering ter zake van deze schade onder algemene of bijzondere titel hebben verkregen". -/
@[artikel "7:907" 1]
def art7_907_lid1_persoon (schadeAan verkregenOnderTitel : Bool) : Bool := schadeAan || verkregenOnderTitel

/-- **Het verzoek vraagt alle vijf de feiten; ontbreekt er één, dan is er geen verbindendverklaring. Wie de vordering onder algemene of bijzondere titel verkreeg, telt mee bij de gedupeerden.** -/
@[artikel "7:907" 1]
theorem art7_907_lid1_stel :
    art7_907_lid1_verzoek true true true true true = true ∧
    art7_907_lid1_verzoek true true true false true = false ∧
    art7_907_lid1_verzoek true true true true false = false ∧
    art7_907_lid1_verzoek true true false true true = false ∧
    art7_907_lid1_verzoek true false true true true = false ∧
    art7_907_lid1_verzoek false true true true true = false ∧
    art7_907_lid1_persoon false true = true ∧
    art7_907_lid1_persoon false false = false := by
  decide

/-! ### Wat de overeenkomst bevat (art. 7:907 lid 2) -/

/-- Art. 7:907 lid 2: de overeenkomst "bevat in ieder geval" de onderdelen a tot en met g. Elk veld is een feit: of de overeenkomst dat onderdeel bevat. -/
@[artikel "7:907" 2]
structure Inhoud907 where
  /-- Onder a: een omschrijving van de gebeurtenis of gebeurtenissen. -/
  gebeurtenis : Bool := false
  /-- Onder b: een omschrijving van de groep of groepen, naar gelang de aard en de ernst van hun schade. -/
  groepen : Bool := false
  /-- Onder c: een zo nauwkeurig mogelijke aanduiding van het aantal personen in de groep of groepen. -/
  aantalPersonen : Bool := false
  /-- Onder d: de vergoeding die aan deze personen wordt toegekend. -/
  vergoeding : Bool := false
  /-- Onder e: de voorwaarden waaraan deze personen moeten voldoen om voor de vergoeding in aanmerking te komen. -/
  voorwaarden : Bool := false
  /-- Onder f: de wijze waarop de vergoeding wordt vastgesteld en kan worden verkregen. -/
  wijzeVanVaststelling : Bool := false
  /-- Onder g: de naam en de woonplaats van degene aan wie de mededeling van art. 7:908 lid 2 en 3 kan worden gedaan. -/
  mededelingAdres : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:907 lid 2: de overeenkomst bevat alle zeven onderdelen. -/
@[artikel "7:907" 2]
def Inhoud907.compleet (i : Inhoud907) : Bool :=
  i.gebeurtenis && i.groepen && i.aantalPersonen && i.vergoeding && i.voorwaarden && i.wijzeVanVaststelling && i.mededelingAdres

/-- **Zonder het adres voor de mededeling, of zonder de voorwaarden, is de overeenkomst niet compleet.** De andere vijf onderdelen staan in `art7_907_lid3_stel`. -/
@[artikel "7:907" 2]
theorem art7_907_lid2_stel :
    ({ gebeurtenis := true, groepen := true, aantalPersonen := true, vergoeding := true, voorwaarden := true, wijzeVanVaststelling := true, mededelingAdres := true } : Inhoud907).compleet = true ∧
    ({ gebeurtenis := true, groepen := true, aantalPersonen := true, vergoeding := true, voorwaarden := true, wijzeVanVaststelling := true } : Inhoud907).compleet = false ∧
    ({ gebeurtenis := true, groepen := true, aantalPersonen := true, vergoeding := true, wijzeVanVaststelling := true, mededelingAdres := true } : Inhoud907).compleet = false := by
  decide

/-! ### De gronden om af te wijzen (art. 7:907 lid 3) -/

/-- De gronden van art. 7:907 lid 3, onder b tot en met h. Onder a is het niet voldoen aan lid 2 (`Inhoud907.compleet`). De onderdelen b tot en met g zijn open normen en dus invoer. Onder h: een rechtspersoon die de vergoedingen verstrekt, en die geen partij is bij de overeenkomst. Elk veld staat op `false`, dan is er geen grond. -/
@[artikel "7:907" 3]
structure Afwijsgronden907 where
  /-- Onder b: de hoogte van de vergoedingen is niet redelijk, gelet op de omvang van de schade, de eenvoud en snelheid waarmee zij verkregen kunnen worden en de mogelijke oorzaken. -/
  vergoedingOnredelijk : Bool := false
  /-- Onder c: onvoldoende zeker dat de rechten uit de overeenkomst kunnen worden nagekomen. -/
  zekerheidOnvoldoende : Bool := false
  /-- Onder d: de overeenkomst voorziet niet in onafhankelijke beslechting van geschillen door een ander dan de rechter die volgens de wet bevoegd zou zijn. -/
  geenOnafhankelijkeBeslechting : Bool := false
  /-- Onder e: de belangen van de personen ten behoeve van wie de overeenkomst is gesloten, zijn anderszins onvoldoende gewaarborgd. -/
  belangenOnvoldoendeGewaarborgd : Bool := false
  /-- Onder f: de stichting of vereniging is niet voldoende representatief voor de belangen van die personen. -/
  onvoldoendeRepresentatief : Bool := false
  /-- Onder g: de groep is van onvoldoende omvang om een verbindendverklaring te rechtvaardigen. -/
  groepTeKlein : Bool := false
  /-- Onder h: er is een rechtspersoon die ingevolge de overeenkomst de vergoedingen verstrekt. -/
  derdeVerstrekt : Bool := false
  /-- Onder h: die rechtspersoon is geen partij bij de overeenkomst. -/
  derdeGeenPartij : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:907 lid 3: "De rechter wijst het verzoek af indien" een van de onderdelen zich voordoet. Het is een verplichting: de rechter weegt de gronden niet tegen elkaar af. -/
@[artikel "7:907" 3]
def art7_907_lid3_afgewezen (i : Inhoud907) (g : Afwijsgronden907) : Bool :=
  !i.compleet || g.vergoedingOnredelijk || g.zekerheidOnvoldoende || g.geenOnafhankelijkeBeslechting || g.belangenOnvoldoendeGewaarborgd || g.onvoldoendeRepresentatief || g.groepTeKlein || (g.derdeVerstrekt && g.derdeGeenPartij)

/-- **Elke grond van lid 3 wijst het verzoek af, ook alleen. Een rechtspersoon die de vergoedingen verstrekt, is geen grond als hij zelf partij is.** -/
@[artikel "7:907" 3]
theorem art7_907_lid3_stel :
    let vol : Inhoud907 := { gebeurtenis := true, groepen := true, aantalPersonen := true, vergoeding := true, voorwaarden := true, wijzeVanVaststelling := true, mededelingAdres := true }
    art7_907_lid3_afgewezen vol {} = false ∧
    art7_907_lid3_afgewezen {} {} = true ∧
    art7_907_lid3_afgewezen vol { vergoedingOnredelijk := true } = true ∧
    art7_907_lid3_afgewezen vol { geenOnafhankelijkeBeslechting := true } = true ∧
    art7_907_lid3_afgewezen vol { derdeVerstrekt := true, derdeGeenPartij := true } = true ∧
    art7_907_lid3_afgewezen vol { derdeVerstrekt := true } = false ∧
    art7_907_lid3_afgewezen vol { derdeGeenPartij := true } = false ∧
    art7_907_lid3_afgewezen vol { zekerheidOnvoldoende := true } = true ∧
    art7_907_lid3_afgewezen { vol with gebeurtenis := false } {} = true ∧
    art7_907_lid3_afgewezen { vol with groepen := false } {} = true ∧
    art7_907_lid3_afgewezen { vol with aantalPersonen := false } {} = true ∧
    art7_907_lid3_afgewezen { vol with vergoeding := false } {} = true ∧
    art7_907_lid3_afgewezen { vol with voorwaarden := false } {} = true ∧
    art7_907_lid3_afgewezen { vol with wijzeVanVaststelling := false } {} = true ∧
    art7_907_lid3_afgewezen { vol with mededelingAdres := false } {} = true ∧
    art7_907_lid3_afgewezen vol { belangenOnvoldoendeGewaarborgd := true } = true ∧
    art7_907_lid3_afgewezen vol { onvoldoendeRepresentatief := true } = true ∧
    art7_907_lid3_afgewezen vol { groepTeKlein := true } = true := by
  decide

/-! ### Aanvullen en wijzigen door de rechter (art. 7:907 lid 4) -/

/-- Art. 7:907 lid 4: de rechter kan de overeenkomst "met instemming van partijen" zelf aanvullen of wijzigen, "of die partijen de gelegenheid geven" dat te doen. `rechterWijzigt` is de eerste weg, die alleen met instemming kan; `partijenDoen` is de tweede. -/
inductive Lid4Route where
  | rechterWijzigt
  | partijenDoen
  deriving DecidableEq, Repr

/-- Art. 7:907 lid 4: welke weg is toegestaan. -/
@[artikel "7:907" 4]
def art7_907_lid4_mag (route : Lid4Route) (instemming : Bool) : Bool :=
  match route with
  | .rechterWijzigt => instemming
  | .partijenDoen => true

/-- Art. 7:907 lid 4, slot: "de rechter vermeldt de aanvulling of wijziging in de beschikking" tot verbindendverklaring. -/
@[artikel "7:907" 4]
def art7_907_lid4_vermeld (aangevuld vermeldInBeschikking : Bool) : Bool :=
  !aangevuld || vermeldInBeschikking

/-- **De rechter wijzigt zelf alleen met instemming; de partijen mogen het ook zelf doen. Een aanvulling van de rechter staat in de beschikking.** -/
@[artikel "7:907" 4]
theorem art7_907_lid4_stel :
    art7_907_lid4_mag .rechterWijzigt false = false ∧ art7_907_lid4_mag .rechterWijzigt true = true ∧
    art7_907_lid4_mag .partijenDoen false = true ∧
    art7_907_lid4_vermeld true false = false ∧ art7_907_lid4_vermeld true true = true ∧
    art7_907_lid4_vermeld false false = true := by
  decide

/-! ### De verjaring na het verzoek (art. 7:907 lid 5) -/

/-- Art. 7:907 lid 5: het verzoek stuit de verjaring van de schadevordering tegen de partijen die zich tot vergoeding hebben verbonden. Een nieuwe termijn van twee jaar begint dan "met de aanvang van de dag, volgende op" een van de gebeurtenissen onder a tot en met d. Die gebeurtenis is een `Einde907`; onder b telt alleen een termijn waarbinnen een gerechtigde een mededeling heeft gedaan (`mededeling`). -/
@[artikel "7:907" 5]
inductive Einde907 where
  /-- Onder a: definitief is beslist welke vergoeding wordt toegekend. -/
  | beslist (dag : Dag)
  /-- Onder b: de termijn van art. 7:908 lid 2 is verstreken, nadat een gerechtigde binnen die termijn een mededeling heeft gedaan. -/
  | termijnVerstreken (dag : Dag) (mededeling : Bool)
  /-- Onder c: onherroepelijk vaststaat dat het verzoek niet tot toewijzing leidt. -/
  | afgewezen (dag : Dag)
  /-- Onder d: de overeenkomst wordt opgezegd overeenkomstig art. 7:908 lid 4. -/
  | opgezegd (dag : Dag)
  deriving DecidableEq, Repr

/-- De dag van de gebeurtenis van art. 7:907 lid 5 (`none`: die is er nog niet). Onder b telt de termijn alleen met een mededeling binnen die termijn. -/
@[artikel "7:907" 5]
def Einde907.dag : Einde907 → Option Dag
  | .beslist d => some d
  | .afgewezen d => some d
  | .opgezegd d => some d
  | .termijnVerstreken d mededeling => if mededeling then some d else none

/-- Art. 7:907 lid 5 met 3:319 lid 2: de laatste dag van de schadevordering. Het verzoek (`verzoekOp`) stuit een vordering die dan nog niet is verjaard; `oorspronkelijk` is haar laatste dag zonder stuiting. De nieuwe termijn van twee jaar
begint op de dag na de gebeurtenis (een `Verjaringstermijn` met de gebeurtenisdag als feit), en maakt de verjaring nooit vroeger dan zij zonder stuiting was geweest. `none`: gestuit, en er loopt nog geen nieuwe termijn. -/
@[artikel "7:907" 5, artikel "3:319" 1, artikel "3:319" 2]
def art7_907_lid5_laatsteDag (oorspronkelijk verzoekOp : Dag) (e : Option Einde907) : Option Dag :=
  if oorspronkelijk < verzoekOp then some oorspronkelijk
  else (e.bind Einde907.dag).map fun d => max oorspronkelijk ({ feit := d, jaren := 2 } : Verjaringstermijn).laatsteDag

/-- Art. 7:907 lid 5: is de schadevordering tegen de partijen op dag `op` verjaard? -/
@[artikel "7:907" 5]
def art7_907_lid5_verjaard (oorspronkelijk verzoekOp : Dag) (e : Option Einde907) (op : Dag) : Bool :=
  isVerjaard (art7_907_lid5_laatsteDag oorspronkelijk verzoekOp e) op

/-- **Na het verzoek loopt er geen verjaring tot de zaak is afgelopen, en daarna is er nog twee jaar, als de oude termijn niet langer liep.** Dat geldt bij elk van de vier gebeurtenissen; een verstreken termijn zonder mededeling telt niet. -/
@[artikel "7:907" 5]
theorem art7_907_lid5_stel (o v d : Dag) (h : v ≤ o) (hd : o ≤ Kalender.jarenLater d 2) :
    (∀ e ∈ [Einde907.beslist d, .termijnVerstreken d true, .afgewezen d, .opgezegd d], art7_907_lid5_laatsteDag o v (some e) = some (Kalender.jarenLater d 2)) ∧
    art7_907_lid5_laatsteDag o v (some (.termijnVerstreken d false)) = none ∧ (∀ op, art7_907_lid5_verjaard o v none op = false) ∧
    art7_907_lid5_verjaard o v (some (.beslist d)) (Kalender.jarenLater d 2) = false ∧
    art7_907_lid5_verjaard o v (some (.beslist d)) (Kalender.jarenLater d 2 + 1) = true := by
  simp [art7_907_lid5_verjaard, art7_907_lid5_laatsteDag, Einde907.dag, isVerjaard, Verjaringstermijn.laatsteDag, Nat.not_lt.mpr h, Nat.max_eq_right hd]

/-- **Een verzoek redt geen vordering die al was verjaard, en bekort geen termijn die nog langer liep.** -/
@[artikel "7:907" 5, artikel "3:319" 2]
theorem art7_907_lid5_grenzen (o v d : Dag) (e : Option Einde907) :
    (o < v → art7_907_lid5_laatsteDag o v e = some o) ∧
    (v ≤ o → Kalender.jarenLater d 2 ≤ o → art7_907_lid5_laatsteDag o v (some (.beslist d)) = some o) := by
  refine ⟨fun h => by simp [art7_907_lid5_laatsteDag, h], fun h hd => ?_⟩
  simp [art7_907_lid5_laatsteDag, Einde907.dag, Verjaringstermijn.laatsteDag, Nat.not_lt.mpr h, Nat.max_eq_left hd]

/-! ### Vervaltermijn (art. 7:907 lid 6) -/

/-- Art. 7:907 lid 6: de overeenkomst "kan bepalen" dat een recht vervalt als de gerechtigde niet binnen "een termijn van ten minste één jaar" na de aanvang van de dag volgende op die van zijn bekendheid met de opeisbaarheid aanspraak maakt. `maanden` is de gekozen lengte. -/
@[artikel "7:907" 6]
def art7_907_lid6_mag (maanden : Nat) : Bool := decide (12 ≤ maanden)

/-- Art. 7:907 lid 6: is het recht op dag `op` vervallen? Ja, als de termijn dan voorbij is en de gerechtigde niet op tijd aanspraak maakte. `bekendOp`: de dag van bekendheid; `aanspraakOp`: de dag van aanspraak (`none`: nog niet). -/
@[artikel "7:907" 6]
def art7_907_lid6_vervallen (bekendOp : Dag) (aanspraakOp : Option Dag) (maanden : Nat) (op : Dag) : Bool :=
  let laatste := Kalender.maandenLater bekendOp maanden
  art7_907_lid6_mag maanden && decide (laatste < op) && !(aanspraakOp.any fun a => decide (a ≤ laatste))

/-- **Een vervaltermijn van minder dan een jaar mag niet.** -/
@[artikel "7:907" 6]
theorem art7_907_lid6_jaar : art7_907_lid6_mag 11 = false ∧ art7_907_lid6_mag 12 = true := by
  decide

/-- **Wie binnen de termijn aanspraak maakt, behoudt het recht; wie een dag te laat is, verliest het.** Zolang de termijn loopt, is er niets vervallen, en een te korte termijn doet niets. -/
@[artikel "7:907" 6]
theorem art7_907_lid6_termijn (d op : Dag) (a : Option Dag) (m : Nat) :
    art7_907_lid6_vervallen d none 12 (Kalender.maandenLater d 12) = false ∧
    art7_907_lid6_vervallen d none 12 (Kalender.maandenLater d 12 + 1) = true ∧
    art7_907_lid6_vervallen d (some (Kalender.maandenLater d 12)) 12 op = false ∧
    art7_907_lid6_vervallen d (some (Kalender.maandenLater d 12 + 1)) 12 (Kalender.maandenLater d 12 + 1) = true ∧
    (m < 12 → art7_907_lid6_vervallen d a m op = false) := by
  refine ⟨?_, ?_, ?_, ?_, fun h => ?_⟩ <;> simp [art7_907_lid6_vervallen, art7_907_lid6_mag]
  omega

/-! ### Analogie en opschorting (art. 7:907 lid 7 en 8) -/

/-- Art. 7:907 lid 7: art. 7:907 en de artikelen 7:908 tot en met 7:910 gelden overeenkomstig voor overeenkomsten die voor benadeelden "een recht scheppen om een andere dan de in lid 1 bedoelde prestatie te vorderen of op een andere wijze een beroep op de overeenkomst te doen". -/
@[artikel "7:907" 7]
def art7_907_lid7_analoog (benadeeld anderePrestatieOfBeroep : Bool) : Bool :=
  benadeeld && anderePrestatieOfBeroep

/-- **De analogie vraagt een benadeelde én een andere prestatie of een ander beroep. Ontbreekt een van beide, dan valt de overeenkomst er niet onder.** -/
@[artikel "7:907" 7]
theorem art7_907_lid7_stel :
    art7_907_lid7_analoog true true = true ∧ art7_907_lid7_analoog true false = false ∧
    art7_907_lid7_analoog false true = false := by
  decide

/-- Art. 7:907 lid 8: de personen ten behoeve van wie de overeenkomst is gesloten, mogen hun verbintenissen opschorten "gedurende de tijd dat het verzoek in behandeling is en zolang daarop niet onherroepelijk is beslist", voor zover de overeenkomst voorziet in de beëindiging van een geschil daaromtrent. `verzoekOp`: de dag van het verzoek; `onherroepelijkOp`: de dag waarop de beslissing onherroepelijk is (`none`: nog niet). De dag van het verzoek telt mee, de dag van onherroepelijkheid niet. -/
@[artikel "7:907" 8]
def art7_907_lid8_opschorten (voorzienInGeschil : Bool) (verzoekOp : Dag) (onherroepelijkOp : Option Dag) (op : Dag) : Bool :=
  voorzienInGeschil && decide (verzoekOp ≤ op) && onherroepelijkOp.all (fun o => decide (op < o))

/-- **Opschorten kan alleen als de overeenkomst het geschil regelt, en alleen van het verzoek tot de onherroepelijke beslissing.** -/
@[artikel "7:907" 8]
theorem art7_907_lid8_stel :
    art7_907_lid8_opschorten true 10 none 10 = true ∧
    art7_907_lid8_opschorten true 10 (some 20) 19 = true ∧
    art7_907_lid8_opschorten true 10 (some 20) 20 = false ∧
    art7_907_lid8_opschorten true 10 none 9 = false ∧
    art7_907_lid8_opschorten false 10 none 15 = false := by
  decide

/-! ## Werking na de verbindendverklaring (art. 7:908) -/

/-- Art. 7:908 lid 1 tot en met 3: zodra het verzoek is toegewezen, heeft de overeenkomst tussen partijen en de gerechtigden "de gevolgen van een vaststellingsovereenkomst waarbij ieder der gerechtigden als partij geldt". `groepslid`: de gerechtigde hoort tot de groep van art. 7:907 lid 1 (`art7_907_lid1_persoon`).
Wie op tijd heeft laten weten niet gebonden te willen zijn (`uitgestapt`: `art7_908_lid2_nietGebonden` of `art7_908_lid3_nietGebonden`), wordt geen partij. Tot die mededeling geldt hij wel als partij. -/
@[artikel "7:908" 1, artikel "7:908" 2, artikel "7:908" 3]
def art7_908_lid1_partij (toegewezen groepslid uitgestapt : Bool) : Bool := toegewezen && groepslid && !uitgestapt

/-- Art. 7:908 lid 2: de rechter bepaalt een termijn van "ten minste drie maanden na" de in art. 1017 lid 3 Rv bedoelde aankondiging van de beschikking. `aankondigingOp`: de dag van die aankondiging (invoer); `termijnEind`: de laatste dag van de termijn. -/
@[artikel "7:908" 2]
def art7_908_lid2_termijnGeldig (aankondigingOp termijnEind : Dag) : Bool :=
  decide (Kalender.maandenLater aankondigingOp 3 ≤ termijnEind)

vereist WetboekVanBurgerlijkeRechtsvordering art "1017" lid 3 voor art7_908_lid2_termijnGeldig omdat "de aankondiging van de beschikking waarvan de termijn van lid 2 loopt"

/-- Art. 7:908 lid 2: een gerechtigde die "binnen een door de rechter te bepalen termijn … door een schriftelijke mededeling" laat weten niet gebonden te willen zijn, is het niet. Die mededeling telt vanaf de dag van de aankondiging en uiterlijk op de laatste dag van de termijn (`mededelingOp`: de dag waarop zij bereikt; `none`: geen mededeling). `schriftelijk`: de mededeling is schriftelijk. `_gegevensOk`: of de gegevens die de rechter de gerechtigde kan laten verstrekken, kloppen; zij doen niets af aan de geldigheid van de mededeling. De tekst zegt dat de mededeling aan de persoon "onder f" van art. 7:907 lid 2 gaat; die persoon staat onder g. Zie BEVINDINGEN.md. De lengte van de termijn (ten minste drie maanden, `art7_908_lid2_termijnGeldig`) controleert deze functie niet: de aanroeper moet die eerst controleren. -/
@[artikel "7:908" 2]
def art7_908_lid2_nietGebonden (_gegevensOk schriftelijk : Bool) (aankondigingOp termijnEind : Dag) (mededelingOp : Option Dag) : Bool :=
  schriftelijk && mededelingOp.any fun d => decide (aankondigingOp ≤ d) && decide (d ≤ termijnEind)

/-- **Een mededeling binnen de termijn werkt, ook op de dag van de aankondiging; een mededeling daarvoor of na de termijn niet. Zij moet schriftelijk zijn. De gegevens doen er niet toe.** -/
@[artikel "7:908" 2, verkeerdeVerwijzing in "7:908" lid 2, staat "7:907" lid 2 onder "f", bedoeld "7:907" lid 2 onder "g"]
theorem art7_908_lid2_stel (a t : Dag) (h : a + 1 ≤ t) (ha : a ≤ t) :
    art7_908_lid2_nietGebonden true true a t (some (a + 1)) = true ∧
    art7_908_lid2_nietGebonden true true a t (some a) = true ∧ art7_908_lid2_nietGebonden true true (a + 1) t (some a) = false ∧
    art7_908_lid2_nietGebonden true true a t (some (t + 1)) = false ∧
    art7_908_lid2_nietGebonden false true a t (some (a + 1)) = true ∧
    art7_908_lid2_nietGebonden true false a t (some (a + 1)) = false ∧
    art7_908_lid2_nietGebonden true true a t none = false := by
  simp [art7_908_lid2_nietGebonden, h, ha]

/-- **Een termijn telt pas vanaf drie maanden na de aankondiging: één dag korter is te kort.** -/
@[artikel "7:908" 2]
theorem art7_908_lid2_drieMaanden :
    art7_908_lid2_termijnGeldig (Datum.nr ⟨2027, 1, 1⟩) (Datum.nr ⟨2027, 3, 31⟩) = false ∧
    art7_908_lid2_termijnGeldig (Datum.nr ⟨2027, 1, 1⟩) (Datum.nr ⟨2027, 4, 1⟩) = true := by
  decide

/-- Art. 7:908 lid 3, eerste zin: een gerechtigde die bij de aankondiging nog niet met zijn schade bekend kon zijn, is niet gebonden als hij "na het bekend worden van zijn schade" schriftelijk laat weten niet gebonden te willen zijn. `onbekendBijAankondiging`: die onbekendheid (invoer); `schriftelijk`: de mededeling is schriftelijk; `bekendOp`: de dag waarop de schade bekend werd; `termijnEind`: de termijn die de partij heeft gesteld (tweede zin), of `none` als er geen termijn is. De lengte van die termijn (ten minste zes maanden, schriftelijk) controleert deze functie niet, want de dag van stellen ontbreekt hier: de aanroeper moet `art7_908_lid3_termijnGeldig` gebruiken. -/
@[artikel "7:908" 3]
def art7_908_lid3_nietGebonden (onbekendBijAankondiging schriftelijk : Bool) (bekendOp : Dag) (mededelingOp : Option Dag)
    (termijnEind : Option Dag) : Bool :=
  onbekendBijAankondiging && schriftelijk && mededelingOp.any fun d => decide (bekendOp ≤ d) && termijnEind.all (fun t => decide (d ≤ t))

/-- Art. 7:908 lid 3, tweede zin: de partij mag daarvoor "een termijn van ten minste zes maanden" stellen, schriftelijk. Lean rekent die vanaf de dag van stellen (`gesteldOp`). De mededeling van naam en woonplaats (derde zin) is geen voorwaarde voor de termijn; zie `art7_908_lid3_mededeling`. -/
@[artikel "7:908" 3]
def art7_908_lid3_termijnGeldig (schriftelijk : Bool) (gesteldOp termijnEind : Dag) : Bool :=
  schriftelijk && decide (Kalender.maandenLater gesteldOp 6 ≤ termijnEind)

/-- Art. 7:908 lid 3, derde zin: wie zo een termijn stelt, deelt daarbij naam en woonplaats mee van degene aan wie de gerechtigde kan schrijven. -/
@[artikel "7:908" 3]
def art7_908_lid3_mededeling (termijnGesteld naamEnWoonplaatsGemeld : Bool) : Bool := !termijnGesteld || naamEnWoonplaatsGemeld

/-- **Na het bekend worden van de schade werkt de mededeling tot de gestelde termijn. Was de schade al bij de aankondiging bekend, dan geldt lid 3 niet, en een mondelinge mededeling werkt niet. Een termijn van zes maanden moet schriftelijk zijn gesteld.** -/
@[artikel "7:908" 3, verkeerdeVerwijzing in "7:908" lid 3, staat "7:907" lid 2 onder "f", bedoeld "7:907" lid 2 onder "g"]
theorem art7_908_lid3_stel (a : Dag) :
    art7_908_lid3_nietGebonden true true 5 (some 7) none = true ∧
    art7_908_lid3_nietGebonden false true 5 (some 7) none = false ∧
    art7_908_lid3_nietGebonden true false 5 (some 7) none = false ∧
    art7_908_lid3_nietGebonden true true 5 (some 5) none = true ∧ art7_908_lid3_nietGebonden true true 5 (some 4) none = false ∧
    art7_908_lid3_mededeling true false = false ∧ art7_908_lid3_mededeling true true = true ∧ art7_908_lid3_mededeling false false = true ∧
    art7_908_lid3_termijnGeldig true (Datum.nr ⟨2027, 1, 1⟩) (Datum.nr ⟨2027, 6, 30⟩) = false ∧
    art7_908_lid3_nietGebonden true true 5 (some 7) (some 6) = false ∧
    art7_908_lid3_nietGebonden true true 5 (some 7) (some 8) = true ∧
    art7_908_lid3_termijnGeldig true a (Kalender.maandenLater a 6) = true ∧
    art7_908_lid3_termijnGeldig false a (Kalender.maandenLater a 6) = false := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide +kernel, by decide, by decide, ?_, ?_⟩ <;> simp [art7_908_lid3_termijnGeldig]

/-- **Een gerechtigde die geen mededeling doet, is gebonden, ook als de schade al bekend is en de partij een termijn heeft gesteld.** -/
@[artikel "7:908" 3]
theorem art7_908_lid3_zonderMededeling :
    art7_908_lid3_nietGebonden true true 5 none none = false ∧
    art7_908_lid3_nietGebonden true true 5 none (some 6) = false := by
  decide

/-- **De mededeling telt ook op de laatste dag van de termijn die de partij heeft gesteld: "waarbinnen" is inclusief. Een dag later telt niet mee.** -/
@[artikel "7:908" 3]
theorem art7_908_lid3_laatsteDag :
    art7_908_lid3_nietGebonden true true 5 (some 6) (some 6) = true ∧
    art7_908_lid3_nietGebonden true true 5 (some 7) (some 6) = false := by
  decide

/-- **Een gerechtigde wordt partij als het verzoek is toegewezen en hij tot de groep behoort, tenzij hij op tijd is uitgestapt.** -/
@[artikel "7:908" 1, artikel "7:907" 1]
theorem art7_908_lid1_stel (t : Bool) :
    art7_908_lid1_partij true (art7_907_lid1_persoon false true) false = true ∧
    art7_908_lid1_partij false (art7_907_lid1_persoon false true) false = false ∧
    art7_908_lid1_partij true (art7_907_lid1_persoon false false) false = false ∧
    art7_908_lid1_partij t true (art7_908_lid2_nietGebonden true true 10 100 (some 50)) = false ∧
    art7_908_lid1_partij t true (art7_908_lid3_nietGebonden true true 200 (some 210) none) = false := by
  cases t <;> decide

/-- De opzegbevoegdheid die een bevrijdingsbeding kan geven (art. 7:908 lid 4). -/
@[artikel "7:908" 4]
structure Opzegbeding where
  /-- De partijen op wie de verplichting tot vergoeding rust, hebben de bevoegdheid gezamenlijk. -/
  gezamenlijk : Bool
  /-- De grond is dat de verbindendverklaring voor te weinig gerechtigden, of op een andere in de overeenkomst vermelde grond, onvoldoende gevolgen heeft. -/
  onvoldoendeGevolgen : Bool
  /-- De laatste dag waarop het beding opzeggen toestaat. -/
  uiterlijk : Dag
  deriving DecidableEq, Repr

/-- Art. 7:908 lid 4, eerste zin: een beding dat een partij ten nadele van de gerechtigden van een verbintenis bevrijdt, is na verbindendverklaring nietig, "tenzij het de partijen op wie een verplichting tot vergoeding van de schade rust gezamenlijk de bevoegdheid geeft om uiterlijk binnen zes maanden na verloop van" de termijn van lid 2 op te zeggen wegens onvoldoende gevolgen. Het gaat om wat het beding toestaat, niet om de dag waarop werkelijk wordt opgezegd. `termijnLid2Eind`: de laatste dag van de termijn van lid 2. De wijze van opzeggen (tweede en derde zin) staat hier niet. -/
@[artikel "7:908" 4]
def art7_908_lid4_nietig (verklaard bevrijdt : Bool) (opzegging : Option Opzegbeding) (termijnLid2Eind : Dag) : Bool :=
  verklaard && bevrijdt && !(opzegging.any fun o =>
    o.gezamenlijk && o.onvoldoendeGevolgen && decide (o.uiterlijk ≤ Kalender.maandenLater termijnLid2Eind 6))

/-- **Na verbindendverklaring is een bevrijdingsbeding nietig, tenzij het een opzegbevoegdheid geeft die gezamenlijk is, op onvoldoende gevolgen rust en hooguit zes maanden na de termijn van lid 2 loopt. Eén dag langer, of één eis minder, en het beding is nietig.** -/
@[artikel "7:908" 4]
theorem art7_908_lid4_stel (t : Dag) :
    art7_908_lid4_nietig true true none t = true ∧
    art7_908_lid4_nietig true true (some ⟨true, true, Kalender.maandenLater t 6⟩) t = false ∧
    art7_908_lid4_nietig true true (some ⟨true, true, Kalender.maandenLater t 6 + 1⟩) t = true ∧
    art7_908_lid4_nietig true true (some ⟨false, true, Kalender.maandenLater t 6⟩) t = true ∧
    art7_908_lid4_nietig true true (some ⟨true, false, Kalender.maandenLater t 6⟩) t = true ∧
    art7_908_lid4_nietig false true none t = false ∧
    art7_908_lid4_nietig true false none t = false := by
  simp [art7_908_lid4_nietig]

/-- Art. 7:908 lid 5, eerste deel: na verbindendverklaring kunnen de partijen die de overeenkomst hebben gesloten zich niet beroepen op de vernietigingsgronden van art. 3:44 lid 3 (bedrog) en art. 6:228 (dwaling). `g` is de grond die zij zouden inroepen. -/
@[artikel "7:908" 5, artikel "3:44" 3, artikel "6:228"]
def art7_908_lid5_partijKanNiet (verklaard : Bool) (g : Gebrek) : Bool :=
  verklaard && (g == .bedrog || g == .dwaling)

/-- Art. 7:908 lid 5, tweede deel: een gerechtigde kan zich niet beroepen op de vernietigingsgrond van art. 7:904 lid 1 (`art7_904_lid1_gebrek`). -/
@[artikel "7:908" 5, artikel "7:904" 1]
def art7_908_lid5_gerechtigdeKanNiet (verklaard : Bool) (g : Gebrek) : Bool :=
  verklaard && g == art7_904_lid1_gebrek

/-- **Na verbindendverklaring blijven partijen met bedrog en dwaling vast, en de gerechtigde met de grond van art. 7:904 lid 1. Bedreiging (art. 3:44 lid 2) is niet genoemd en blijft open.** -/
@[artikel "7:908" 5]
theorem art7_908_lid5_stel :
    art7_908_lid5_partijKanNiet true .bedrog = true ∧
    art7_908_lid5_partijKanNiet true .dwaling = true ∧
    art7_908_lid5_partijKanNiet true .bedreiging = false ∧
    art7_908_lid5_partijKanNiet false .bedrog = false ∧
    art7_908_lid5_gerechtigdeKanNiet true art7_904_lid1_gebrek = true ∧
    art7_908_lid5_gerechtigdeKanNiet true .bedrog = false ∧
    art7_908_lid5_gerechtigdeKanNiet false art7_904_lid1_gebrek = false := by
  decide

/-! ## Vergoeding en restant (art. 7:909–7:910) -/

/-- Art. 7:909 lid 1: een definitieve beslissing over de vergoeding, "ingevolge de overeenkomst genomen", is bindend. `definitiefIngevolge`: die beslissing is zo genomen (invoer). `onaanvaardbaar`: zij, of de wijze van totstandkoming, is naar redelijkheid en billijkheid onaanvaardbaar (invoer). -/
@[artikel "7:909" 1]
def art7_909_lid1_bindend (definitiefIngevolge onaanvaardbaar : Bool) : Bool :=
  definitiefIngevolge && !onaanvaardbaar

/-- Art. 7:909 lid 1, tweede zin: bij een onaanvaardbare beslissing "is de rechter bevoegd over de vergoeding te beslissen". -/
@[artikel "7:909" 1]
def art7_909_lid1_rechter (definitiefIngevolge onaanvaardbaar : Bool) : Bool :=
  definitiefIngevolge && onaanvaardbaar

/-- Art. 7:909 lid 2: wordt de beslissing niet binnen een daartoe te stellen redelijke termijn verkregen, dan is de rechter bevoegd. -/
@[artikel "7:909" 2]
def art7_909_lid2_rechter (binnenRedelijkeTermijn : Bool) : Bool := !binnenRedelijkeTermijn

/-- Art. 7:909 lid 3: na verbindendverklaring kan de stichting of vereniging van art. 7:907 lid 1 nakoming jegens een gerechtigde vorderen, "tenzij deze zich daartegen verzet". -/
@[artikel "7:909" 3]
def art7_909_lid3_vorderen (verklaard stichting verzet : Bool) : Bool :=
  verklaard && stichting && !verzet

/-- Art. 7:909 lid 4: de gerechtigde ontvangt geen vergoeding "waardoor hij in een duidelijk voordeliger positie zou geraken". `duidelijkVoordeliger`: die open norm (invoer). -/
@[artikel "7:909" 4]
def art7_909_lid4_toegestaan (duidelijkVoordeliger : Bool) : Bool := !duidelijkVoordeliger

/-- **Een definitieve beslissing die niet onaanvaardbaar is, is bindend; een onaanvaardbare laat de rechter over de vergoeding beslissen. Een te late beslissing ook. Nakoming vordert de stichting alleen als de gerechtigde zich niet verzet, en niemand krijgt een duidelijk voordeliger positie.** -/
@[artikel "7:909" 1, artikel "7:909" 2, artikel "7:909" 3, artikel "7:909" 4]
theorem art7_909_lid1_4_stel :
    art7_909_lid1_bindend true false = true ∧
    art7_909_lid1_bindend true true = false ∧
    art7_909_lid1_rechter true true = true ∧
    art7_909_lid1_rechter true false = false ∧
    art7_909_lid2_rechter false = true ∧
    art7_909_lid2_rechter true = false ∧
    art7_909_lid3_vorderen true true false = true ∧
    art7_909_lid3_vorderen true true true = false ∧
    art7_909_lid3_vorderen false true false = false ∧
    art7_909_lid4_toegestaan true = false ∧
    art7_909_lid4_toegestaan false = true := by
  decide

/-- Art. 7:909 lid 5, eerste zin: kunnen de partijen met betaling van een vastgesteld bedrag volstaan, en overschrijdt het totaal van de verschuldigde vergoedingen dat bedrag, dan worden de nadien nog verschuldigde vergoedingen "naar evenredigheid verminderd tot het beloop van het dan nog overgebleven bedrag". `totaalTeVoldoen`: het in de overeenkomst vastgestelde bedrag; `alVoldaan`: wat tot dan is betaald; `totaalVerschuldigd`: de som van alle verschuldigde vergoedingen; `nadien`: de nog verschuldigde vergoedingen. `afwijkendeWijze`: de overeenkomst kiest een andere wijze van vermindering (tweede zin); bij een overschrijding is het resultaat dan `none`, want die wijze staat in de overeenkomst. Zonder overschrijding is er niets te verminderen. Eis (samenhang): `nadien.sum + alVoldaan = totaalVerschuldigd`; zonder die eis kan een vergoeding hoger uitkomen dan in `nadien` (zie `art7_909_lid5_geenStijging`). -/
@[artikel "7:909" 5]
def art7_909_lid5_nadien (totaalTeVoldoen alVoldaan totaalVerschuldigd : Nat) (nadien : List Nat) (afwijkendeWijze : Bool) : Option (List Nat) :=
  if totaalTeVoldoen < totaalVerschuldigd then
    (if afwijkendeWijze then none else some (evenredig (totaalTeVoldoen - alVoldaan) nadien))
  else some nadien

/-- Art. 7:909 lid 5, derde zin: de betaling van een nog verschuldigde vergoeding kan worden opgeschort "indien in verband met het in de eerste en tweede zin bepaalde op redelijke gronden kan worden betwijfeld welk bedrag dient te worden voldaan". `vastBedrag`: de partijen kunnen met een vastgesteld bedrag volstaan (eerste zin);
`redelijkeTwijfel`: die open norm (invoer). Dat het totaal al te hoog is, hoeft niet vast te staan. -/
@[artikel "7:909" 5]
def art7_909_lid5_opschorten (vastBedrag redelijkeTwijfel : Bool) : Bool := vastBedrag && redelijkeTwijfel

/-- **Overschrijdt het totaal het bedrag, dan krijgen de nog verschuldigde vergoedingen naar evenredigheid samen niet meer dan wat er nog is. Overschrijdt het niet, dan blijven zij staan.** -/
@[artikel "7:909" 5]
theorem art7_909_lid5_stel :
    art7_909_lid5_nadien 100 20 120 [60, 40] false = some [48, 32] ∧
    art7_909_lid5_nadien 100 20 90 [30, 40] false = some [30, 40] ∧
    art7_909_lid5_nadien 100 20 120 [60, 40] true = none ∧
    art7_909_lid5_nadien 100 20 90 [30, 40] true = some [30, 40] ∧
    art7_909_lid5_nadien 100 20 100 [40, 40] true = some [40, 40] := by
  decide

/-- **Is het fonds misschien te klein, dan mag de betaling wachten, ook als dat nog niet vaststaat.** Zonder redelijke twijfel, of zonder vast bedrag, niet. -/
@[artikel "7:909" 5]
theorem art7_909_lid5_twijfel :
    art7_909_lid5_opschorten true true = true ∧ art7_909_lid5_opschorten true false = false ∧ art7_909_lid5_opschorten false true = false := by
  decide

/-- **De nog verschuldigde vergoedingen samen blijven binnen het bedrag dat na de betaling nog overblijft.** -/
@[artikel "7:909" 5]
theorem art7_909_lid5_nietMeer (tv av tot : Nat) (nadien l : List Nat) (h : tv < tot)
    (hl : art7_909_lid5_nadien tv av tot nadien false = some l) : l.sum ≤ tv - av := by
  simp [art7_909_lid5_nadien, h] at hl
  subst hl
  exact evenredig_nietMeer _ _

/-- **Met de samenhang komt geen nog verschuldigde vergoeding hoger uit dan zij was: het restant gaat naar evenredigheid, en elk bedrag (`l` tegenover `nadien`, paar voor paar) blijft onder het oorspronkelijke.** Kloppen de bedragen niet met elkaar, dan kan de uitkomst hoger zijn; zie `art7_909_lid5_zonderSamenhang`. -/
@[artikel "7:909" 5]
theorem art7_909_lid5_geenStijging (tv av tot : Nat) (nadien l : List Nat) (h : tv < tot)
    (hs : nadien.sum + av = tot)
    (hl : art7_909_lid5_nadien tv av tot nadien false = some l) :
    ∀ p ∈ l.zip nadien, p.1 ≤ p.2 := by
  have hb : tv - av ≤ nadien.sum := by omega
  have key : ∀ ds : List Nat, (∀ d ∈ ds, (tv - av) * d / nadien.sum ≤ d) →
      ∀ p ∈ (ds.map fun d => (tv - av) * d / nadien.sum).zip ds, p.1 ≤ p.2 := by
    intro ds
    induction ds with
    | nil => intro _ p hp; simp at hp
    | cons x xs ih =>
      intro hf p hp
      rw [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hf x (by simp)
      · exact ih (fun d hd => hf d (by simp [hd])) p hp
  simp [art7_909_lid5_nadien, h] at hl
  subst hl
  exact key nadien fun d _ => Nat.div_le_of_le_mul (Nat.mul_le_mul hb (Nat.le_refl d))

/-- **Zonder die samenhang gaat een vergoeding omhoog**: hier 20 in plaats van 10, omdat het opgegeven totaal niet klopt. -/
theorem art7_909_lid5_zonderSamenhang : art7_909_lid5_nadien 20 0 30 [10] false = some [20] := by decide

/-- Art. 7:910 lid 1: zijn naast de partijen die de vergoeding hebben toegezegd "andere schuldenaren hoofdelijk aansprakelijk", dan geldt art. 6:14 overeenkomstig, en "wordt de overeenkomst geacht mede een beding in te houden als in die bepaling bedoeld", tenzij van een andere bedoeling blijkt. `andereVerdeling`: de verdeling van die andere schuldenaren (art. 6:6); alleen `hoofdelijk` telt. `andersBedoeld`: er blijkt een andere bedoeling (invoer). Het beding van art. 6:14 is de toezegging om de vordering te verminderen met de bijdrage: deze regel levert `true` als die toezegging geacht wordt te zijn gedaan. -/
@[artikel "7:910" 1, artikel "6:14", artikel "6:6"]
def art7_910_lid1_beding (andereVerdeling : VerdelingAansprakelijkheid) (andersBedoeld : Bool) : Bool :=
  (match andereVerdeling with
    | .hoofdelijk => true
    | _ => false) && !andersBedoeld

/-- **Bij hoofdelijke medeschuldenaren bevrijdt een afstand de bijdrage niet, tenzij het beding van art. 6:14 geacht wordt te zijn gemaakt. Dan is de bijdrage nul en wordt de vordering met de bijdrage verminderd. Is er geen hoofdelijkheid, dan blijft de bijdrage staan.** -/
@[artikel "7:910" 1, artikel "6:14"]
theorem art7_910_lid1_stel (bijdrage vordering : Nat) :
    art6_14_bijdrageNaAfstand bijdrage vordering true (art7_910_lid1_beding .hoofdelijk false) = (0, vordering - bijdrage) ∧
    art6_14_bijdrageNaAfstand bijdrage vordering true (art7_910_lid1_beding .hoofdelijk true) = (bijdrage, vordering) ∧
    art6_14_bijdrageNaAfstand bijdrage vordering true (art7_910_lid1_beding .gelijk false) = (bijdrage, vordering) := by
  simp [art7_910_lid1_beding, art6_14_bijdrageNaAfstand]

/-- Art. 7:910 lid 2: de partijen die "door betaling van een in de overeenkomst vastgesteld bedrag" hebben voldaan, terwijl er een restant is overgebleven, kunnen de rechter vragen dat restant uit te keren. Zijn het er meer, dan "gezamenlijk". `voldaanMetVastBedrag`: die betaling (invoer); `allenVerzoeken`: elke partij die zich verbond, doet mee aan het verzoek; `restant`: het overgebleven bedrag. -/
@[artikel "7:910" 2]
def art7_910_lid2_verzoek (voldaanMetVastBedrag allenVerzoeken : Bool) (restant : Nat) : Bool :=
  voldaanMetVastBedrag && allenVerzoeken && decide (0 < restant)

/-- Art. 7:910 lid 2: bij meer partijen gaat het restant "in evenredigheid van ieders bijdrage" naar elke partij. `bijdragen`: de bijdrage van elke partij. -/
@[artikel "7:910" 2]
def art7_910_lid2_uitkering (restant : Nat) (bijdragen : List Nat) : List Nat :=
  evenredig restant bijdragen

/-- Het verzoek om het gehele restant, of om een deel daarvan. -/
inductive Restantverzoek where
  | geheel
  | deel
  deriving DecidableEq, Repr

/-- Art. 7:910 lid 2, tweede zin: de rechter wijst af indien "onvoldoende aannemelijk is dat na uitkering van het gehele restant alle gerechtigden tot een vergoeding zijn voldaan, dan wel onvoldoende aannemelijk is dat na uitkering van een deel van het restant alle gerechtigden tot een vergoeding nog kunnen worden voldaan". Leeskeuze: de eerste grond geldt voor een verzoek om het gehele restant, de tweede voor een verzoek om een deel. `geheelAannemelijk` en `deelAannemelijk` zijn invoer. -/
@[artikel "7:910" 2]
def art7_910_lid2_afgewezen (verzoek : Restantverzoek) (geheelAannemelijk deelAannemelijk : Bool) : Bool :=
  match verzoek with
  | .geheel => !geheelAannemelijk
  | .deel => !deelAannemelijk

/-- **Alleen samen kunnen de betalers het restant terugvragen, en het gaat naar evenredigheid van de bijdragen. Een verzoek wordt afgewezen volgens de grond die bij die soort verzoek hoort.** -/
@[artikel "7:910" 2]
theorem art7_910_lid2_stel :
    art7_910_lid2_verzoek true true 100 = true ∧
    art7_910_lid2_verzoek true false 100 = false ∧
    art7_910_lid2_verzoek true true 0 = false ∧
    art7_910_lid2_verzoek false true 100 = false ∧
    art7_910_lid2_uitkering 100 [1, 3] = [25, 75] ∧
    art7_910_lid2_afgewezen .geheel false true = true ∧
    art7_910_lid2_afgewezen .geheel true false = false ∧
    art7_910_lid2_afgewezen .deel true false = true ∧
    art7_910_lid2_afgewezen .deel false true = false := by
  decide

/-- **Een restant van één cent is ook een restant, dus de partij kan uitkering verzoeken. Zonder voldoening door het vaste bedrag kan zij dat niet.** -/
@[artikel "7:910" 2]
theorem art7_910_lid2_eenCent :
    art7_910_lid2_verzoek true true 1 = true ∧
    art7_910_lid2_verzoek false true 1 = false := by
  decide

end Wetgeving.BurgerlijkWetboek
