import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.EigenAandelen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Structuurregime

/-!
# Burgerlijk Wetboek Boek 2, titel 4 afdeling 3: kapitaalvermindering, jaarrekening en winst (art. 2:99–2:105)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Kapitaalvermindering (art. 2:99) -/

/-- Hoe het geplaatste kapitaal kleiner wordt. -/
@[artikel "2:99" 1, artikel "2:99" 2, artikel "2:99" 3, artikel "2:99" 4]
inductive Verminderingswijze where
  /-- Intrekken van aandelen die de nv zelf houdt of waarvan zij de certificaten houdt. -/
  | eigenAandelenIntrekken
  /-- Intrekken van alle aandelen van een soort met terugbetaling. `vooraf`: dat stond voor de uitgifte al in de statuten. -/
  | heleSoortIntrekken (vooraf : Bool)
  /-- Intrekken van uitgelote aandelen van een soort. -/
  | uitgeloteIntrekken (vooraf uitgeloot : Bool)
  /-- Andere aandelen intrekken. -/
  | andereIntrekken
  /-- Afstempelen: het bedrag van de aandelen verlagen bij statutenwijziging. `terugbetaling`: met gedeeltelijke terugbetaling of ontheffing van de stortingsplicht. `evenredig`: naar evenredigheid, op alle aandelen (met terugbetaling) of op alle
  aandelen van dezelfde soort. `alleenDezeSoortVooraf`: voor de uitgifte is bepaald dat terugbetaling alleen op deze soort kan. `allenStemmenIn`: alle betrokken aandeelhouders. -/
  | afstempelen (terugbetaling evenredig alleenDezeSoortVooraf allenStemmenIn : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:99 lid 2–4: deze vermindering kan. `evenredig` ziet bij een soort als bedoeld in lid 4 op de aandelen van die soort. -/
@[artikel "2:99" 2, artikel "2:99" 3, artikel "2:99" 4]
def Verminderingswijze.kan : Verminderingswijze → Bool
  | .eigenAandelenIntrekken => true
  | .heleSoortIntrekken vooraf => vooraf
  | .uitgeloteIntrekken vooraf uitgeloot => vooraf && uitgeloot
  | .andereIntrekken => false
  | .afstempelen _ evenredig _ allen => evenredig || allen

/-- Wie bij een ongelijke terugbetaling moet instemmen: art. 2:99 lid 4 vraagt evenredigheid over alle aandelen, of over één soort als dat voor de uitgifte zo is bepaald; lid 3 (zonder terugbetaling) altijd per soort. Uitkomst: de evenredigheid wordt per
soort bekeken. -/
@[artikel "2:99" 3, artikel "2:99" 4]
def Verminderingswijze.perSoort : Verminderingswijze → Bool
  | .afstempelen terugbetaling _ alleenDezeSoortVooraf _ => !terugbetaling || alleenDezeSoortVooraf
  | _ => false

/-- Een besluit tot kapitaalvermindering. -/
@[artikel "2:99" 1, artikel "2:99" 5, artikel "2:99" 6, artikel "2:99" 7]
structure Verminderingsbesluit where
  wijze : Verminderingswijze
  /-- Lid 1: het besluit wijst de aandelen aan en regelt de uitvoering. -/
  aandelenEnUitvoering : Bool := true
  stemming : Stemming
  /-- Lid 5 en 6: de stemming van elke soort waarvan de rechten achteruitgaan. -/
  soorten : List Stemming := []
  /-- Lid 7: de oproeping noemt doel en wijze van uitvoering, en het voorstel lag ter inzage (art. 2:123). -/
  oproepingMetDoel : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:99: het besluit is geldig genomen. -/
@[artikel "2:99" 1, artikel "2:99" 5, artikel "2:99" 6, artikel "2:99" 7]
def Verminderingsbesluit.geldig (v : Verminderingsbesluit) : Bool :=
  v.wijze.kan && v.aandelenEnUitvoering && v.stemming.zwaarderBijLageOpkomst && v.soorten.all (·.zwaarderBijLageOpkomst) && v.oproepingMetDoel

/-- **De meerderheid kan jouw aandelen niet zomaar intrekken.** Alleen als dat al in de statuten stond toen je ze kocht. Ongelijk terugbetalen kan alleen als iedereen het goed vindt, en een benadeelde soort stemt apart. -/
theorem art2_99_intrekken : let s : Stemming := { voor := 6, uitgebracht := 10, vertegenwoordigd := 50, geplaatst := 100 }
    let b (w : Verminderingswijze) : Verminderingsbesluit := { wijze := w, stemming := s }
    (b .eigenAandelenIntrekken).geldig = true ∧ (b .andereIntrekken).geldig = false ∧ (b (.heleSoortIntrekken false)).geldig = false ∧ (b (.heleSoortIntrekken true)).geldig = true ∧ (b (.uitgeloteIntrekken true false)).geldig = false ∧
    (b (.uitgeloteIntrekken false true)).geldig = false ∧ (b (.afstempelen true false false false)).geldig = false ∧ (b (.afstempelen true false false true)).geldig = true ∧ (b (.afstempelen true true false false)).geldig = true ∧
    ({ b .eigenAandelenIntrekken with stemming := { s with vertegenwoordigd := 49 } } : Verminderingsbesluit).geldig = false ∧ ({ b .eigenAandelenIntrekken with soorten := [{ s with vertegenwoordigd := 49 }] } : Verminderingsbesluit).geldig = false ∧
    ({ b .eigenAandelenIntrekken with soorten := [s] } : Verminderingsbesluit).geldig = true ∧
    ({ b .eigenAandelenIntrekken with oproepingMetDoel := false } : Verminderingsbesluit).geldig = false ∧ ({ b .eigenAandelenIntrekken with aandelenEnUitvoering := false } : Verminderingsbesluit).geldig = false := by decide

/-- **Zonder terugbetaling kijkt de wet per soort of het eerlijk gaat, met terugbetaling over alle aandelen**, tenzij voor de uitgifte iets anders was bepaald. -/
theorem art2_99_perSoort (e a : Bool) : (Verminderingswijze.afstempelen false e false a).perSoort = true ∧ (Verminderingswijze.afstempelen true e false a).perSoort = false ∧ (Verminderingswijze.afstempelen true e true a).perSoort = true ∧
    Verminderingswijze.eigenAandelenIntrekken.perSoort = false := by cases e <;> cases a <;> decide

/-! ## Verzet van schuldeisers (art. 2:100) -/

/-- Een vermindering en de schuldeisers. -/
@[artikel "2:100" 1, artikel "2:100" 3, artikel "2:100" 5, artikel "2:100" 6, artikel "2:100" 7]
structure Verminderingsverzet where
  /-- Het besluit ligt bij het handelsregister en dat is in een landelijk dagblad aangekondigd op deze dag. -/
  aangekondigd : Option Dag
  /-- Tijdig ingediende verzoeken tot verzet die nog niet zijn ingetrokken of (uitvoerbaar) opgeheven. -/
  lopendVerzet : Nat := 0
  /-- Lid 6: verlaagd wegens verlies: het nieuwe kapitaal en het eigen vermogen. -/
  wegensVerlies : Option (Nat × Int) := none
  /-- Lid 7: een beleggingsmaatschappij met veranderlijk kapitaal trekt wettig verkregen eigen aandelen in. -/
  fondsTrektEigenIn : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:100 lid 6 en 7: schuldeisers hebben geen verzet: het kapitaal gaat wegens verlies omlaag en wordt niet lager dan het eigen vermogen, of het is een beleggingsfonds. -/
@[artikel "2:100" 6, artikel "2:100" 7]
def Verminderingsverzet.zonderVerzet (v : Verminderingsverzet) : Bool := v.fondsTrektEigenIn || v.wegensVerlies.any fun (nieuw, eigen) => decide (eigen ≤ (nieuw : Int))

/-- Art. 2:100 lid 3: het verzet is op tijd ingediend: binnen twee maanden na de aankondiging. -/
@[artikel "2:100" 3]
def Verminderingsverzet.opTijd (v : Verminderingsverzet) (ingediend : Dag) : Bool := v.aangekondigd.any fun d => binnenTermijn d (.maanden 2) (some ingediend)

/-- Art. 2:100 lid 1, 5 en 6: het besluit is op deze dag van kracht, en een nodige akte van statutenwijziging mag worden verleden. -/
@[artikel "2:100" 1, artikel "2:100" 5, artikel "2:100" 6]
def Verminderingsverzet.vanKracht (v : Verminderingsverzet) (op : Dag) : Bool :=
  v.zonderVerzet || (v.aangekondigd.any (fun d => (AlgemeneTermijnenwet.einddag d (.maanden 2)).any (· < op)) && v.lopendVerzet == 0)

/-- Art. 2:100 lid 2–4: de rechter verklaart het verzet gegrond. De schuldeiser maakt aannemelijk dat de vermindering twijfel wekt over zijn betaling; de nv heeft geen (voldoende) waarborg gegeven, ook niet binnen de termijn die de rechter gaf. -/
@[artikel "2:100" 2, artikel "2:100" 3, artikel "2:100" 4]
def art2_100_gegrond (twijfelAannemelijk alGenoegWaarborg vermogenGenoeg waarborgGegeven : Bool) : Bool := twijfelAannemelijk && !alGenoegWaarborg && !vermogenGenoeg && !waarborgGegeven

/-- Art. 2:100 lid 4, tweede zin: is het kapitaal al verminderd, dan kan de rechter in hoger beroep of cassatie alleen nog een waarborg bevelen, met een dwangsom. -/
@[artikel "2:100" 4]
def art2_100_lid4_bevelWaarborg (rechtsmiddelIngesteld alVerminderd : Bool) : Bool := rechtsmiddelIngesteld && alVerminderd

/-- **Voordat er geld naar de aandeelhouders gaat, krijgen de schuldeisers twee maanden om nee te zeggen.** Wordt er alleen een verlies weggeboekt, dan hoeft dat niet: er verdwijnt niets uit de kas. -/
theorem art2_100_tweeMaanden : let d := Datum.nr ⟨2026, 9, 1⟩; let v : Verminderingsverzet := { aangekondigd := some d }
    v.opTijd (Datum.nr ⟨2026, 11, 2⟩) = true ∧ v.opTijd (Datum.nr ⟨2026, 11, 3⟩) = false ∧ v.vanKracht (Datum.nr ⟨2026, 11, 2⟩) = false ∧ v.vanKracht (Datum.nr ⟨2026, 11, 3⟩) = true ∧
    ({ v with lopendVerzet := 1 } : Verminderingsverzet).vanKracht (Datum.nr ⟨2027, 11, 3⟩) = false ∧ ({ v with aangekondigd := none } : Verminderingsverzet).vanKracht (Datum.nr ⟨2027, 11, 3⟩) = false ∧
    ({ v with wegensVerlies := some (100, 100) } : Verminderingsverzet).vanKracht d = true ∧ ({ v with wegensVerlies := some (99, 100) } : Verminderingsverzet).vanKracht d = false ∧ ({ v with fondsTrektEigenIn := true } : Verminderingsverzet).vanKracht d = true ∧
    art2_100_gegrond true false false false = true ∧ art2_100_gegrond true false false true = false ∧ art2_100_gegrond true true false false = false ∧ art2_100_gegrond true false true false = false ∧ art2_100_gegrond false false false false = false ∧
    art2_100_lid4_bevelWaarborg true true = true ∧ art2_100_lid4_bevelWaarborg true false = false ∧ art2_100_lid4_bevelWaarborg false true = false := by decide +kernel

/-! ## De jaarrekening (art. 2:101, 2:102 en 2:104) -/

/-- Art. 2:101 lid 1: de laatste dag om de jaarrekening op te maken: vijf maanden na het boekjaar, met hooguit vijf maanden uitstel. Zijn er effecten op een gereglementeerde markt, dan vier maanden zonder uitstel, behalve als art. 5:25g lid 2 of 3 Wft
geldt. -/
@[artikel "2:101" 1]
def art2_101_opmaakUiterlijk (eindeBoekjaar : Dag) (effecten : Notering) (uitzonderingWft : Bool) (verleend : Nat) (bijzondereOmstandigheden : Bool) : Dag :=
  if effecten.beurs && !uitzonderingWft then opmaakUiterlijk eindeBoekjaar 4 0 0 false else opmaakUiterlijk eindeBoekjaar 5 5 verleend bijzondereOmstandigheden

vereist WetOpHetFinancieelToezicht art "5:25g" lid 2 voor art2_101_opmaakUiterlijk omdat "art. 2:101 lid 1: wanneer de termijn van vier maanden niet geldt"
vereist WetOpHetFinancieelToezicht art "5:25g" lid 3 voor art2_101_opmaakUiterlijk omdat "art. 2:101 lid 1: wanneer de termijn van vier maanden niet geldt"

/-- De jaarstukken van een nv. -/
@[artikel "2:101" 1, artikel "2:101" 2, artikel "2:102" 1]
structure Jaarstukken where
  /-- Ter inzage op kantoor, en vanaf de oproep met gratis afschrift voor houders van aandelen en van met medewerking uitgegeven certificaten. -/
  terInzageMetAfschrift : Bool := true
  ondertekendOfReden : Bool := true
  metBestuursverslag : Bool := true
  /-- De nv gebruikt de groepsvrijstelling van art. 2:403. -/
  groepsvrijstelling : Bool := false
  overigeGegevens : List OverigGegeven := []
  /-- Een structuurvennootschap stuurt de jaarrekening ook aan de ondernemingsraad. -/
  naarOndernemingsraad : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:101 lid 1 en 2 en 2:102 lid 1: de stukken voldoen. -/
@[artikel "2:101" 1, artikel "2:101" 2, artikel "2:102" 1]
def Jaarstukken.voldoen (j : Jaarstukken) (g : Grootte) (structuurregime : Bool) : Bool :=
  j.terInzageMetAfschrift && j.ondertekendOfReden && (j.metBestuursverslag || g == .klein || j.groepsvrijstelling) && (!structuurregime || j.naarOndernemingsraad) &&
    [OverigGegeven.accountantsverklaring, .winstbestemming, .bijzondereZeggenschap, .stemrechtlozeAandelen, .nevenvestigingen].all fun o => !o.verplicht .naamlozeVennootschap g || j.overigeGegevens.contains o

/-- Wat er in de statuten over de jaarrekening staat (art. 2:101 lid 4–6). -/
@[artikel "2:101" 4, artikel "2:101" 5, artikel "2:101" 6]
inductive Jaarrekeningbepaling where
  /-- Vaststelling heeft de goedkeuring van een orgaan of derde nodig. -/
  | goedkeuringVereist
  /-- Iemand kan voorschriften of bindende voorstellen geven voor de jaarrekening of een post ervan. -/
  | bindendVoorstel
  /-- Een orgaan beslist hoeveel van de winst wordt gereserveerd of hoe het verlies wordt verwerkt. -/
  | reserveringDoor (o : Vennootschapsorgaan)
  deriving DecidableEq, Repr

/-- Art. 2:101 lid 4–6: de bepaling kan in de statuten staan. -/
@[artikel "2:101" 4, artikel "2:101" 5, artikel "2:101" 6]
def Jaarrekeningbepaling.toegestaan : Jaarrekeningbepaling → Bool
  | .reserveringDoor o => o.orgaan
  | _ => false

/-- Art. 2:101 lid 3: wie de jaarrekening vaststelt, en of dat kwijting inhoudt. -/
@[artikel "2:101" 3]
def art2_101_lid3_vaststelling (apartKwijting : Bool) : Vennootschapsorgaan × Bool := (.algemeneVergadering, apartKwijting)

/-- Art. 2:101 lid 7: de minister kan ontheffing geven. Van het opmaken nooit als er effecten op een gereglementeerde markt zijn. -/
@[artikel "2:101" 7]
def art2_101_lid7_ontheffing (verzocht gewichtigeRedenen vanOpmaken : Bool) (effecten : Notering) : Bool := verzocht && gewichtigeRedenen && !(vanOpmaken && effecten.beurs)

/-- **Een beursfonds heeft vier maanden, een gewone nv vijf en met uitstel tien.** Uitstel kan alleen als er iets bijzonders is, en de beurs wacht nooit. -/
theorem art2_101_termijnen : let e := art2_10a_eindeBoekjaar 2025 none
    art2_101_opmaakUiterlijk e .gereglementeerdeMarkt false 5 true = Datum.nr ⟨2026, 4, 30⟩ ∧ art2_101_opmaakUiterlijk e .geen false 0 false = Datum.nr ⟨2026, 5, 31⟩ ∧ art2_101_opmaakUiterlijk e .geen false 6 true = Datum.nr ⟨2026, 10, 31⟩ ∧
    art2_101_opmaakUiterlijk e .geen false 5 false = Datum.nr ⟨2026, 5, 31⟩ ∧ art2_101_opmaakUiterlijk e .gereglementeerdeMarkt true 0 false = Datum.nr ⟨2026, 5, 31⟩ ∧ art2_101_opmaakUiterlijk e .multilateraleHandelsfaciliteit false 1 true = Datum.nr ⟨2026, 6, 30⟩ := by
  decide +kernel

/-- **Over de cijfers heeft niemand een veto**: niet de commissarissen, niet de grootaandeelhouder en niet de bank. Wel kan een ander orgaan beslissen wat er met de winst gebeurt. Wie de cijfers vaststelt, scheldt de bestuurders niets kwijt. -/
theorem art2_101_geenVeto : Jaarrekeningbepaling.goedkeuringVereist.toegestaan = false ∧ Jaarrekeningbepaling.bindendVoorstel.toegestaan = false ∧ (Jaarrekeningbepaling.reserveringDoor .raadVanCommissarissen).toegestaan = true ∧
    (Jaarrekeningbepaling.reserveringDoor .buitenstaander).toegestaan = false ∧ art2_101_lid3_vaststelling false = (.algemeneVergadering, false) ∧ art2_101_lid7_ontheffing true true true .gereglementeerdeMarkt = false ∧
    art2_101_lid7_ontheffing true true false .gereglementeerdeMarkt = true ∧ art2_101_lid7_ontheffing true true true .geen = true ∧ art2_101_lid7_ontheffing true false true .geen = false ∧ art2_101_lid7_ontheffing false true true .geen = false := by decide

/-- **Een structuurvennootschap moet haar ondernemingsraad de cijfers sturen.** Een kleine nv kan zonder bestuursverslag, een grote niet. -/
theorem art2_101_stukken : let alles : List OverigGegeven := [.accountantsverklaring, .winstbestemming, .bijzondereZeggenschap, .stemrechtlozeAandelen, .nevenvestigingen]
    Jaarstukken.voldoen { metBestuursverslag := false } .klein false = true ∧ Jaarstukken.voldoen { metBestuursverslag := false, overigeGegevens := alles } .groot false = false ∧
    Jaarstukken.voldoen { metBestuursverslag := false, groepsvrijstelling := true, overigeGegevens := alles } .groot false = true ∧ Jaarstukken.voldoen { overigeGegevens := alles } .groot true = false ∧
    Jaarstukken.voldoen { overigeGegevens := alles, naarOndernemingsraad := true } .groot true = true ∧ Jaarstukken.voldoen { overigeGegevens := alles.tail } .groot false = false ∧ Jaarstukken.voldoen { ondertekendOfReden := false } .klein false = false ∧
    Jaarstukken.voldoen { terInzageMetAfschrift := false } .klein false = false := by decide

/-- Wie op kantoor de jaarstukken komt lezen. -/
@[artikel "2:102" 1, artikel "2:102" 2, artikel "2:94c" 5]
inductive Stukkenlezer where
  /-- Houder van een aandeel, of van een certificaat dat met medewerking van de nv is uitgegeven. -/
  | houder
  | ander
  deriving DecidableEq, Repr

/-- Art. 2:102 en 2:94c lid 5: hij mag de stukken inzien, en wat een afschrift hooguit kost. Anderen kunnen dat alleen als er aandelen, certificaten of schuldbrieven aan toonder zijn, voor de stukken die openbaar moeten worden, en tot die bij het
handelsregister liggen. Dezelfde regel geldt voor de stukken bij een aankoop van een oprichter. -/
@[artikel "2:102" 1, artikel "2:102" 2, artikel "2:94c" 5]
def Stukkenlezer.inzage (l : Stukkenlezer) (stukkenAanToonder moetOpenbaar gedeponeerd : Bool) (kostprijs : Nat) : Option Nat := match l with
  | .houder => some 0
  | .ander => if stukkenAanToonder && moetOpenbaar && !gedeponeerd then some kostprijs else none

/-- **Een buitenstaander kan de cijfers op kantoor lezen als er papieren aan toonder rondgaan**, want dan weet niemand wie de houders zijn. Liggen zij bij de Kamer van Koophandel, dan moet hij daarheen. -/
theorem art2_102_buitenstaander (t m g : Bool) (k : Nat) : Stukkenlezer.houder.inzage t m g k = some 0 ∧ Stukkenlezer.ander.inzage true true false k = some k ∧ Stukkenlezer.ander.inzage true true true k = none ∧
    Stukkenlezer.ander.inzage false m g k = none ∧ Stukkenlezer.ander.inzage t false g k = none := by cases t <;> cases m <;> cases g <;> simp [Stukkenlezer.inzage]

/-! ## Winst uitkeren (art. 2:105) -/

/-- Een uitkering aan aandeelhouders of andere winstgerechtigden. -/
@[artikel "2:105" 2, artikel "2:105" 3, artikel "2:105" 4]
inductive Winstuitkering where
  /-- Na de vaststelling van een jaarrekening waaruit blijkt dat het kan. -/
  | naJaarrekening (vastgesteldOp : Option Dag)
  /-- Tussentijds: de statuten laten het toe, met een vermogensopstelling naar deze stand, met aanvaardbare methoden en de te reserveren bedragen, en getekend of met opgave van reden. -/
  | tussentijds (statutenLatenToe : Bool) (standOp : Dag) (opstellingInOrde : Bool)
  deriving DecidableEq, Repr

/-- De eerste dag van de derde maand voor de maand van een dag. -/
@[artikel "2:105" 4]
def eersteDagDerdeMaandVoor (d : Dag) : Dag :=
  let x := Kalender.datumVan d
  if 4 ≤ x.maand then Datum.nr ⟨x.jaar, x.maand - 3, 1⟩ else Datum.nr ⟨x.jaar - 1, x.maand + 9, 1⟩

/-- Art. 2:105 lid 2–4: de uitkering is geoorloofd: hooguit wat vrij is, en na de jaarrekening of op grond van een verse vermogensopstelling. `bekend`: de dag waarop het besluit bekend wordt gemaakt. -/
@[artikel "2:105" 2, artikel "2:105" 3, artikel "2:105" 4]
def Winstuitkering.geoorloofd (w : Winstuitkering) (v : Vermogensstand) (bedrag : Nat) (bekend : Dag) : Bool :=
  decide (bedrag ≤ v.vrij) && match w with
    | .naJaarrekening op => op.any (· ≤ bekend)
    | .tussentijds s op ok => s && ok && decide (eersteDagDerdeMaandVoor bekend ≤ op ∧ op ≤ bekend)

/-- Art. 2:105 lid 4, laatste zin: de opstelling ligt binnen acht dagen na de bekendmaking bij het handelsregister. -/
@[artikel "2:105" 4]
def art2_105_lid4_neergelegd (bekend : Dag) (neergelegd : Option Dag) : Bool := binnenTermijn bekend (.dagen 8) neergelegd

/-- Art. 2:105 lid 8: de uitkering is "in strijd met het tweede of vierde lid": meer dan er vrij is, of tussentijds zonder grond in de statuten of goede vermogensopstelling. Uitkeren vóór de vaststelling van de jaarrekening (lid 3) staat er niet bij. -/
@[artikel "2:105" 8]
def Winstuitkering.strijdMetLid2Of4 (w : Winstuitkering) (v : Vermogensstand) (bedrag : Nat) (bekend : Dag) : Bool := match w with
  | .naJaarrekening _ => decide (v.vrij < bedrag)
  | .tussentijds .. => !w.geoorloofd v bedrag bekend

/-- Art. 2:105 lid 8: wat een ontvanger terugbetaalt van zo'n uitkering: alles, als hij wist of behoorde te weten dat het niet mocht. -/
@[artikel "2:105" 8]
def art2_105_lid8_terug (strijdMetLid2Of4 wistOfBehoorde : Bool) (ontvangen : Nat) : Nat := if strijdMetLid2Of4 && wistOfBehoorde then ontvangen else 0

/-- **Betaalt de nv dividend voordat de jaarrekening is vastgesteld, dan is dat fout, maar terugbetalen op grond van lid 8 hoeft niet.** Is er meer betaald dan vrij was, dan wel, als de ontvanger het kon weten. -/
theorem art2_105_teVroeg : let d := Datum.nr ⟨2026, 9, 15⟩; let v : Vermogensstand := ⟨1000, 500, 100⟩; let vroeg := Winstuitkering.naJaarrekening none
    vroeg.geoorloofd v 400 d = false ∧ art2_105_lid8_terug (vroeg.strijdMetLid2Of4 v 400 d) true 50 = 0 ∧ art2_105_lid8_terug (vroeg.strijdMetLid2Of4 v 401 d) true 50 = 50 ∧ art2_105_lid8_terug (vroeg.strijdMetLid2Of4 v 401 d) false 50 = 0 ∧
    (Winstuitkering.tussentijds false d true).strijdMetLid2Of4 v 1 d = true ∧ (Winstuitkering.tussentijds true d true).strijdMetLid2Of4 v 1 d = false := by decide +kernel

/-- **Een nv kan niet uitkeren wat zij nodig heeft om haar kapitaal te dekken**, en twee keer hetzelfde uitkeren kan ook niet. -/
theorem art2_105_kapitaal (v : Vermogensstand) (b : Nat) (d : Dag) (hb : 0 < b) (h : (Winstuitkering.naJaarrekening (some d)).geoorloofd v b d = true) :
    (v.gestortEnOpgevraagd + v.verplichteReserves : Int) ≤ (v.na b).eigenVermogen ∧ (Winstuitkering.naJaarrekening (some d)).geoorloofd (v.na v.vrij) b d = false := by
  simp [Winstuitkering.geoorloofd] at h ⊢
  exact ⟨(Vermogensstand.vrij_grens v b hb).1 h, by rw [Vermogensstand.vrij_na]; omega⟩

/-- **Een interim-dividend in september mag op cijfers van 1 juni rusten, niet op die van mei.** -/
theorem art2_105_interim : let d := Datum.nr ⟨2026, 9, 15⟩; let v : Vermogensstand := ⟨1000, 500, 100⟩
    (Winstuitkering.tussentijds true (Datum.nr ⟨2026, 6, 1⟩) true).geoorloofd v 400 d = true ∧ (Winstuitkering.tussentijds true (Datum.nr ⟨2026, 5, 31⟩) true).geoorloofd v 400 d = false ∧
    (Winstuitkering.tussentijds false (Datum.nr ⟨2026, 6, 1⟩) true).geoorloofd v 400 d = false ∧ (Winstuitkering.tussentijds true (Datum.nr ⟨2026, 6, 1⟩) false).geoorloofd v 400 d = false ∧
    (Winstuitkering.tussentijds true (Datum.nr ⟨2026, 6, 1⟩) true).geoorloofd v 401 d = false ∧ (Winstuitkering.tussentijds true (d + 1) true).geoorloofd v 1 d = false ∧ (Winstuitkering.tussentijds true d true).geoorloofd v 1 d = true ∧
    eersteDagDerdeMaandVoor (Datum.nr ⟨2026, 2, 10⟩) = Datum.nr ⟨2025, 11, 1⟩ ∧ eersteDagDerdeMaandVoor (Datum.nr ⟨2026, 3, 10⟩) = Datum.nr ⟨2025, 12, 1⟩ ∧ eersteDagDerdeMaandVoor (Datum.nr ⟨2026, 4, 10⟩) = Datum.nr ⟨2026, 1, 1⟩ ∧
    (Winstuitkering.naJaarrekening none).geoorloofd v 1 d = false ∧ (Winstuitkering.naJaarrekening (some (d + 1))).geoorloofd v 1 d = false ∧ (Winstuitkering.naJaarrekening (some d)).geoorloofd v 1 d = true ∧
    art2_105_lid4_neergelegd d (some (d + 8)) = true ∧ art2_105_lid4_neergelegd d (some (d + 9)) = false := by decide +kernel

/-- Een aandeel bij de verdeling van de winst. -/
@[artikel "2:105" 5, artikel "2:105" 6]
structure Winstaandeel where
  /-- Het bedrag van de verplichte stortingen op het nominale bedrag. -/
  verplichtGestort : Nat
  /-- De nv houdt het zelf. -/
  vanVennootschap : Bool := false
  deriving DecidableEq, Repr

/-- Wat de statuten over de verdeling bepalen (art. 2:105 lid 1, 5, 6 en 9). -/
@[artikel "2:105" 1, artikel "2:105" 5, artikel "2:105" 6, artikel "2:105" 9]
structure Winstregeling where
  /-- Een ander deel gaat naar anderen dan aandeelhouders. -/
  voorAnderen : Nat := 0
  /-- Eigen aandelen tellen niet mee. -/
  zonderEigen : Bool := false
  /-- Een andere verdeelsleutel dan de verplichte stortingen, per aandeel. -/
  sleutel : Option (List Nat) := none
  deriving DecidableEq, Repr

/-- Art. 2:105 lid 1, 5 en 6: de winst per aandeel: naar wat verplicht is gestort, waarbij eigen aandelen meetellen, voor zover de statuten niet anders bepalen. -/
@[artikel "2:105" 1, artikel "2:105" 5, artikel "2:105" 6]
def Winstregeling.verdeel (r : Winstregeling) (winst : Nat) (as : List Winstaandeel) : List Nat :=
  let gewicht := r.sleutel.getD (as.map (·.verplichtGestort))
  evenredig (winst - r.voorAnderen) ((as.zip gewicht).map fun (a, g) => if r.zonderEigen && a.vanVennootschap then 0 else g)

/-- Art. 2:105 lid 9: de sleutel sluit geen aandeelhouder helemaal uit. -/
@[artikel "2:105" 9]
def Winstregeling.toegestaan (r : Winstregeling) : Bool := r.sleutel.all (·.all (0 < ·))

/-- **Wie maar een kwart stortte, krijgt een kwart van het dividend**, tenzij de statuten anders bepalen. Aandelen zonder enig winstrecht kan een nv niet uitgeven. -/
theorem art2_105_kwart : Winstregeling.verdeel {} 1000 [{ verplichtGestort := 100 }, { verplichtGestort := 25 }] = [800, 200] ∧
    Winstregeling.verdeel {} 1000 [{ verplichtGestort := 100 }, { verplichtGestort := 100, vanVennootschap := true }] = [500, 500] ∧
    Winstregeling.verdeel { zonderEigen := true } 1000 [{ verplichtGestort := 100 }, { verplichtGestort := 100, vanVennootschap := true }] = [1000, 0] ∧ Winstregeling.verdeel { voorAnderen := 200 } 1000 [{ verplichtGestort := 1 }] = [800] ∧
    Winstregeling.verdeel { sleutel := some [1, 1] } 1000 [{ verplichtGestort := 100 }, { verplichtGestort := 25 }] = [500, 500] ∧ Winstregeling.toegestaan { sleutel := some [1, 0] } = false ∧ Winstregeling.toegestaan { sleutel := some [1, 1] } = true ∧
    Winstregeling.toegestaan {} = true := by decide

/-- Art. 2:105 lid 7: de laatste dag om een betaalbaar dividend te vorderen: vijf jaar (art. 3:308), of een langere vervaltermijn uit de statuten. Zo'n bepaling geldt ook tussen certificaathouder en aandeelhouder. -/
@[artikel "2:105" 7]
def art2_105_lid7_laatsteDag (betaalbaar : Dag) (statutenJaren : Option Nat) : Option Dag :=
  match statutenJaren with
  | some j => if 5 < j then some (Kalender.jarenLater betaalbaar j) else (Vordering.periodiek betaalbaar).laatsteDag
  | none => (Vordering.periodiek betaalbaar).laatsteDag

/-- Art. 2:105 lid 10: hoeveel van de winst van een soort aandelen voor haar houders wordt gereserveerd: alleen als de statuten dat bepalen. -/
@[artikel "2:105" 10]
def art2_105_lid10_reserveren (inStatuten : Bool) (winstSoort gevraagd : Nat) : Nat := if inStatuten then min winstSoort gevraagd else 0

/-- **Vergeten dividend is na vijf jaar weg, en de statuten kunnen je alleen meer tijd geven.** De termijn is die van art. 3:308 voor alles wat per jaar wordt betaald. -/
theorem art2_105_vergeten (w g : Nat) : let d := Datum.nr ⟨2021, 5, 1⟩
    art2_105_lid7_laatsteDag d none = some (Datum.nr ⟨2026, 5, 1⟩) ∧ art2_105_lid7_laatsteDag d (some 3) = some (Datum.nr ⟨2026, 5, 1⟩) ∧ art2_105_lid7_laatsteDag d (some 6) = some (Datum.nr ⟨2027, 5, 1⟩) ∧ art2_105_lid10_reserveren true w g ≤ w ∧
    art2_105_lid10_reserveren false w g = 0 ∧ art2_105_lid10_reserveren true 100 40 = 40 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, Nat.min_le_left _ _, rfl, by decide⟩

/-- **Zonder aankondiging in de krant begint er geen verzettermijn**, en kan er dus ook geen aflopen. -/
theorem art2_100_zonderKrant (d : Dag) : ({ aangekondigd := none } : Verminderingsverzet).opTijd d = false ∧ ({ aangekondigd := none } : Verminderingsverzet).vanKracht d = false := by simp [Verminderingsverzet.opTijd, Verminderingsverzet.vanKracht, Verminderingsverzet.zonderVerzet]

end Wetgeving.BurgerlijkWetboek
