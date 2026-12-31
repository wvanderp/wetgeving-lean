import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.EigenAandelen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Structuurregime

/-!
# Burgerlijk Wetboek Boek 2, titel 4 afdeling 3: kapitaalvermindering, jaarrekening en winst (art. 2:99–2:105)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## De voorbereiding van een voorstel (art. 2:123, ook voor 2:99 lid 7) -/

/-- De voorbereiding van een voorstel tot statutenwijziging. "Hetgeen in dit artikel met betrekking tot aandeelhouders is bepaald", geldt ook voor certificaathouders (lid 4), en bij een bv
voor andere vergadergerechtigden (art. 2:233 lid 4). -/
@[artikel "2:123" 1, artikel "2:123" 2, artikel "2:123" 3, artikel "2:123" 4, artikel "2:233" 1, artikel "2:233" 2, artikel "2:233" 3, artikel "2:233" 4]
structure Wijzigingsvoorstel where
  /-- Lid 1: vermeld bij de oproeping. -/
  gemeld : Bool := true
  /-- Lid 2: "tegelijkertijd" met de oproeping op kantoor neergelegd. -/
  tegelijkNeergelegd : Bool := true
  /-- Lid 2: "waarin de voorgedragen wijziging woordelijk is opgenomen". -/
  woordelijk : Bool := true
  /-- Lid 2: "ter inzage voor iedere aandeelhouder tot de afloop der vergadering". -/
  inzageTotAfloop : Bool := true
  /-- Lid 4: certificaathouders (bij een bv: andere vergadergerechtigden) konden het ook inzien. -/
  inzageAnderen : Bool := true
  /-- Lid 3: aandeelhouders konden van de nederlegging tot de vergadering kosteloos een afschrift krijgen. -/
  gratisAfschrift : Bool := true
  /-- Lid 4: de anderen ook. -/
  gratisAfschriftAnderen : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:123 lid 1, 2 en 4: gemeld en op tijd en volledig ter inzage. Zonder dit kan volgens art. 2:114 lid 2, dat lid 2 van overeenkomstige toepassing verklaart, niet gewoon worden besloten. -/
@[artikel "2:123" 1, artikel "2:123" 2, artikel "2:123" 4, artikel "2:233" 1, artikel "2:233" 2, artikel "2:233" 4]
def Wijzigingsvoorstel.terInzage (v : Wijzigingsvoorstel) : Bool := v.gemeld && v.tegelijkNeergelegd && v.woordelijk && v.inzageTotAfloop && v.inzageAnderen

/-- Art. 2:123: aan alle plichten is voldaan, ook aan de kosteloze afschriften van lid 3. -/
@[artikel "2:123" 1, artikel "2:123" 2, artikel "2:123" 3, artikel "2:123" 4, artikel "2:233" 3, artikel "2:233" 4]
def Wijzigingsvoorstel.inOrde (v : Wijzigingsvoorstel) : Bool := v.terInzage && v.gratisAfschrift && v.gratisAfschriftAnderen

/-- Art. 2:123 lid 2 en 2:114 lid 2: er kan over het voorstel wettig worden besloten: het lag goed ter inzage, of de vergadering is voltallig en eenstemmig. Voor een geweigerd afschrift (lid 3) geldt art. 2:114
lid 2 niet; dat raakt alleen `Wijzigingsvoorstel.inOrde`. -/
@[artikel "2:123" 2, artikel "2:123" 4]
def art2_123_kanBesluiten (v : Wijzigingsvoorstel) (s : Stemming) : Bool := v.terInzage || s.eenstemmigVoltallig

/-! ## Kapitaalvermindering (art. 2:99) -/

/-- Over welke aandelen een verlaging gelijk is verdeeld (art. 2:99 lid 3 en 4). -/
@[artikel "2:99" 3, artikel "2:99" 4]
inductive Verlagingsverdeling where
  | alleAandelen
  /-- Alleen de aandelen van één soort, onderling naar evenredigheid. -/
  | binnenSoort
  /-- Binnen elke soort naar evenredigheid, maar per soort verschillend: soort A tien en soort B twintig procent. Lid 3 laat dat toe, lid 4 niet. -/
  | perSoortVerschillend
  | ongelijk
  deriving DecidableEq, Repr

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
  /-- Afstempelen: het bedrag van de aandelen verlagen bij statutenwijziging. `terugbetaling`: met gedeeltelijke terugbetaling of ontheffing van de stortingsplicht. `alleenDezeSoortVooraf`: voor de uitgifte is in de statuten bepaald dat
  terugbetaling alleen op deze soort kan. `allenStemmenIn`: alle betrokken aandeelhouders. -/
  | afstempelen (terugbetaling : Bool) (verdeling : Verlagingsverdeling) (alleenDezeSoortVooraf allenStemmenIn : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:99 lid 3 en 4: de verlaging mag tot één soort beperkt blijven: zonder terugbetaling of ontheffing altijd ("op alle aandelen van een zelfde soort"), met terugbetaling alleen als dat voor de uitgifte van die soort zo is bepaald. -/
@[artikel "2:99" 3, artikel "2:99" 4]
def Verminderingswijze.perSoort : Verminderingswijze → Bool
  | .afstempelen terugbetaling _ alleenDezeSoortVooraf _ => !terugbetaling || alleenDezeSoortVooraf
  | _ => false

/-- Art. 2:99 lid 1 en 2:208 lid 1: het bedrag van aandelen verminderen gebeurt "bij statutenwijziging", intrekken niet. -/
@[artikel "2:99" 1, artikel "2:208" 1]
def Verminderingswijze.bijStatutenwijziging : Verminderingswijze → Bool
  | .afstempelen .. => true
  | _ => false

/-- Art. 2:99 lid 2–4: deze vermindering kan. Van de evenredigheid mag worden afgeweken als alle betrokken aandeelhouders instemmen. -/
@[artikel "2:99" 2, artikel "2:99" 3, artikel "2:99" 4]
def Verminderingswijze.kan : Verminderingswijze → Bool
  | .eigenAandelenIntrekken => true
  | .heleSoortIntrekken vooraf => vooraf
  | .uitgeloteIntrekken vooraf uitgeloot => vooraf && uitgeloot
  | .andereIntrekken => false
  | .afstempelen t v vooraf allen => allen || v == .alleAandelen || (v == .binnenSoort && (Verminderingswijze.afstempelen t v vooraf allen).perSoort) || (v == .perSoortVerschillend && !t)

/-- Een besluit tot kapitaalvermindering. -/
@[artikel "2:99" 1, artikel "2:99" 5, artikel "2:99" 6, artikel "2:99" 7]
structure Verminderingsbesluit where
  wijze : Verminderingswijze
  /-- Lid 1: het besluit wijst de aandelen aan en regelt de uitvoering. -/
  aandelenEnUitvoering : Bool := true
  stemming : Stemming
  /-- Lid 5 en 6: de stemming van elke soort waarvan de rechten achteruitgaan. -/
  soorten : List Stemming := []
  /-- Lid 7: de oproeping vermeldt het doel en de wijze van uitvoering. -/
  doelEnWijzeVermeld : Bool := true
  /-- Lid 7: hoe het voorstel is neergelegd ("Het tweede, derde en vierde lid van artikel 123"). -/
  voorstel : Wijzigingsvoorstel := {}
  deriving DecidableEq, Repr

/-- Art. 2:99 lid 1 en 7: de vergadering kan wettig besluiten: de oproeping vermeldt doel en wijze van uitvoering, en het voorstel lag ter inzage zoals bij een statutenwijziging (art. 2:123 lid 2–4). Bij afstempelen worden de statuten gewijzigd; dan geldt art. 2:123
lid 1 zelf en is ook die wijziging gemeld. Stemt het hele kapitaal voor, dan doet een gebrek er niet toe (art. 2:114 lid 2). -/
@[artikel "2:99" 1, artikel "2:99" 7]
def Verminderingsbesluit.voorbereid (v : Verminderingsbesluit) : Bool :=
  art2_123_kanBesluiten { v.voorstel with gemeld := v.doelEnWijzeVermeld && (v.voorstel.gemeld || !v.wijze.bijStatutenwijziging) } v.stemming

/-- Art. 2:99: het besluit is geldig genomen. -/
@[artikel "2:99" 1, artikel "2:99" 5, artikel "2:99" 6, artikel "2:99" 7]
def Verminderingsbesluit.geldig (v : Verminderingsbesluit) : Bool :=
  v.wijze.kan && v.aandelenEnUitvoering && v.stemming.zwaarderBijLageOpkomst && v.soorten.all (·.zwaarderBijLageOpkomst) && v.voorbereid

/-- Art. 2:99 lid 4, eerste zin: gedeeltelijke terugbetaling op aandelen of ontheffing van de stortingsplicht kan "slechts … ter uitvoering van een besluit tot vermindering van het bedrag van de aandelen". `besluit`: het besluit dat wordt uitgevoerd. -/
@[artikel "2:99" 4]
def art2_99_lid4_terugbetalingKan (besluit : Option Verminderingsbesluit) : Bool :=
  besluit.any fun v => v.geldig && match v.wijze with
    | .afstempelen terugbetaling _ _ _ => terugbetaling
    | _ => false

/-- **De meerderheid kan jouw aandelen niet zomaar intrekken.** Alleen als dat al in de statuten stond toen je ze kocht. Ongelijk terugbetalen kan alleen als iedereen het goed vindt, en een benadeelde soort stemt apart. -/
theorem art2_99_intrekken : let s : Stemming := { voor := 6, uitgebracht := 10, vertegenwoordigd := 50, geplaatst := 100 }
    let b (w : Verminderingswijze) : Verminderingsbesluit := { wijze := w, stemming := s }
    (b .eigenAandelenIntrekken).geldig = true ∧ (b .andereIntrekken).geldig = false ∧ (b (.heleSoortIntrekken false)).geldig = false ∧ (b (.heleSoortIntrekken true)).geldig = true ∧ (b (.uitgeloteIntrekken true false)).geldig = false ∧
    (b (.uitgeloteIntrekken false true)).geldig = false ∧ (b (.afstempelen true .ongelijk false false)).geldig = false ∧ (b (.afstempelen true .ongelijk false true)).geldig = true ∧ (b (.afstempelen true .alleAandelen false false)).geldig = true ∧
    ({ b .eigenAandelenIntrekken with stemming := { s with vertegenwoordigd := 49 } } : Verminderingsbesluit).geldig = false ∧ ({ b .eigenAandelenIntrekken with soorten := [{ s with vertegenwoordigd := 49 }] } : Verminderingsbesluit).geldig = false ∧
    ({ b .eigenAandelenIntrekken with soorten := [s] } : Verminderingsbesluit).geldig = true ∧
    ({ b .eigenAandelenIntrekken with doelEnWijzeVermeld := false } : Verminderingsbesluit).geldig = false ∧ ({ b .eigenAandelenIntrekken with aandelenEnUitvoering := false } : Verminderingsbesluit).geldig = false := by decide

/-- **Alleen de preferente aandeelhouders terugbetalen kan niet, tenzij dat voor de uitgifte al zo was bepaald.** Een verlies mag wel op één soort worden afgeboekt, als het daarbinnen gelijk gaat. -/
theorem art2_99_perSoort (a : Bool) : (Verminderingswijze.afstempelen true .binnenSoort false false).kan = false ∧ (Verminderingswijze.afstempelen true .binnenSoort true false).kan = true ∧
    (Verminderingswijze.afstempelen false .binnenSoort false false).kan = true ∧ (Verminderingswijze.afstempelen false .ongelijk a false).kan = false ∧ (Verminderingswijze.afstempelen true .ongelijk true false).kan = false ∧
    (Verminderingswijze.afstempelen true .alleAandelen a false).kan = true ∧ (Verminderingswijze.afstempelen false .perSoortVerschillend a false).kan = true ∧ (Verminderingswijze.afstempelen true .perSoortVerschillend a false).kan = false ∧ (Verminderingswijze.afstempelen true .binnenSoort false true).kan = true ∧ Verminderingswijze.eigenAandelenIntrekken.perSoort = false := by cases a <;> decide

/-- **Is iedereen er en stemt iedereen voor, dan doet een slordige oproeping er niet toe.** Mist er één aandeel of één stem, dan wel. Bij afstempelen moet ook de statutenwijziging zijn gemeld, bij intrekken niet. En geld teruggeven op een aandeel kan alleen als het bedrag van dat aandeel omlaag gaat. -/
theorem art2_99_lid7_voltallig : let s : Stemming := { voor := 100, uitgebracht := 100, vertegenwoordigd := 100, geplaatst := 100 }; let v : Verminderingsbesluit := { wijze := .afstempelen true .alleAandelen false false, stemming := s }
    let zonder (v : Verminderingsbesluit) : List Verminderingsbesluit := [{ v with doelEnWijzeVermeld := false }, { v with voorstel := { woordelijk := false } }]
    (zonder v).map (·.geldig) = [true, true] ∧ ({ v with voorstel := { gemeld := false } } : Verminderingsbesluit).geldig = true ∧
    ({ v with stemming := { s with voor := 99 }, voorstel := { gemeld := false } } : Verminderingsbesluit).geldig = false ∧ ({ v with stemming := { s with voor := 99 } } : Verminderingsbesluit).geldig = true ∧
    ({ v with wijze := .eigenAandelenIntrekken, stemming := { s with voor := 99 }, voorstel := { gemeld := false } } : Verminderingsbesluit).geldig = true ∧ (zonder { v with stemming := { s with voor := 99 } }).map (·.geldig) = [false, false] ∧ (zonder { v with stemming := { s with vertegenwoordigd := 99 } }).map (·.geldig) = [false, false] ∧
    art2_99_lid4_terugbetalingKan none = false ∧ art2_99_lid4_terugbetalingKan (some v) = true ∧ art2_99_lid4_terugbetalingKan (some { v with aandelenEnUitvoering := false }) = false ∧
    art2_99_lid4_terugbetalingKan (some { v with wijze := .afstempelen false .alleAandelen false false }) = false ∧ art2_99_lid4_terugbetalingKan (some { v with wijze := .eigenAandelenIntrekken }) = false := by decide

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
  /-- Lid 7: de nv is misschien een beleggingsmaatschappij met veranderlijk kapitaal. -/
  fonds : Option Beleggingsfonds := none
  /-- Lid 7: hoe het kapitaal omlaag gaat, en of de nv die aandelen wettig heeft verkregen. -/
  wijze : Verminderingswijze := .andereIntrekken
  wettigVerkregen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:100 lid 7: het artikel geldt niet: een beleggingsmaatschappij met veranderlijk kapitaal trekt "wettig verkregen eigen aandelen" in. -/
@[artikel "2:100" 7]
def Verminderingsverzet.nietVanToepassing (v : Verminderingsverzet) : Bool := v.fonds.any (·.veranderlijkKapitaal) && v.wijze == .eigenAandelenIntrekken && v.wettigVerkregen

/-- Art. 2:100 lid 6: het kapitaal gaat "wegens geleden verliezen" omlaag en wordt niet lager dan het eigen vermogen. Dan "behoeft zij geen waarborg te geven en wordt het besluit onmiddellijk van kracht". -/
@[artikel "2:100" 6]
def Verminderingsverzet.dektVerlies (v : Verminderingsverzet) : Bool := v.wegensVerlies.any fun (nieuw, eigen) => decide (eigen ≤ (nieuw : Int))

/-- Art. 2:100 lid 3: het verzet is op tijd ingediend: binnen twee maanden na de aankondiging. -/
@[artikel "2:100" 3]
def Verminderingsverzet.opTijd (v : Verminderingsverzet) (ingediend : Dag) : Bool := v.aangekondigd.any fun d => binnenTermijn d (.maanden 2) (some ingediend)

/-- Art. 2:100 lid 1 en 5–7: het besluit is op deze dag van kracht, en een nodige akte van statutenwijziging mag worden verleden. -/
@[artikel "2:100" 1, artikel "2:100" 5, artikel "2:100" 6, artikel "2:100" 7]
def Verminderingsverzet.vanKracht (v : Verminderingsverzet) (op : Dag) : Bool :=
  v.nietVanToepassing || v.dektVerlies || (v.aangekondigd.any (fun d => (AlgemeneTermijnenwet.einddag d (.maanden 2)).any (· < op)) && v.lopendVerzet == 0)

/-- Art. 2:100 lid 2–4: de rechter verklaart het verzet gegrond. De schuldeiser maakt aannemelijk dat de vermindering twijfel wekt over zijn betaling; de nv heeft geen (voldoende) waarborg gegeven, ook niet binnen de termijn die de rechter gaf. -/
@[artikel "2:100" 2, artikel "2:100" 3, artikel "2:100" 4]
def art2_100_gegrond (twijfelAannemelijk alGenoegWaarborg vermogenGenoeg waarborgGegeven : Bool) : Bool := twijfelAannemelijk && !alGenoegWaarborg && !vermogenGenoeg && !waarborgGegeven

/-- Art. 2:100 lid 2, 3, 6 en 7: de rechter verklaart dit verzet gegrond: op tijd ingediend, "met vermelding van de waarborg die wordt verlangd", en gegrond volgens `art2_100_gegrond`. Hoeft de nv volgens lid 6 geen waarborg te geven, dan is er geen grond. -/
@[artikel "2:100" 2, artikel "2:100" 3, artikel "2:100" 6, artikel "2:100" 7]
def Verminderingsverzet.gegrond (v : Verminderingsverzet) (ingediend : Dag) (waarborgVermeld twijfelAannemelijk alGenoegWaarborg vermogenGenoeg waarborgGegeven : Bool) : Bool :=
  !v.nietVanToepassing && !v.dektVerlies && v.opTijd ingediend && waarborgVermeld && art2_100_gegrond twijfelAannemelijk alGenoegWaarborg vermogenGenoeg waarborgGegeven

/-- Art. 2:100 lid 4, tweede zin: is het kapitaal al verminderd, dan kan de rechter in hoger beroep of cassatie alleen nog een waarborg bevelen, met een dwangsom. -/
@[artikel "2:100" 4]
def art2_100_lid4_bevelWaarborg (rechtsmiddelIngesteld alVerminderd : Bool) : Bool := rechtsmiddelIngesteld && alVerminderd

/-- **Voordat er geld naar de aandeelhouders gaat, krijgen de schuldeisers twee maanden om nee te zeggen.** Wordt er alleen een verlies weggeboekt, dan hoeft dat niet: er verdwijnt niets uit de kas. -/
theorem art2_100_tweeMaanden : let d := Datum.nr ⟨2026, 9, 1⟩; let v : Verminderingsverzet := { aangekondigd := some d }
    v.opTijd (Datum.nr ⟨2026, 11, 2⟩) = true ∧ v.opTijd (Datum.nr ⟨2026, 11, 3⟩) = false ∧ v.vanKracht (Datum.nr ⟨2026, 11, 2⟩) = false ∧ v.vanKracht (Datum.nr ⟨2026, 11, 3⟩) = true ∧
    ({ v with lopendVerzet := 1 } : Verminderingsverzet).vanKracht (Datum.nr ⟨2027, 11, 3⟩) = false ∧ ({ v with aangekondigd := none } : Verminderingsverzet).vanKracht (Datum.nr ⟨2027, 11, 3⟩) = false ∧
    ({ v with wegensVerlies := some (100, 100) } : Verminderingsverzet).vanKracht d = true ∧ ({ v with wegensVerlies := some (99, 100) } : Verminderingsverzet).vanKracht d = false ∧ ({ v with fonds := some {}, wijze := .eigenAandelenIntrekken, wettigVerkregen := true } : Verminderingsverzet).vanKracht d = true ∧
    art2_100_gegrond true false false false = true ∧ art2_100_gegrond true false false true = false ∧ art2_100_gegrond true true false false = false ∧ art2_100_gegrond true false true false = false ∧ art2_100_gegrond false false false false = false ∧
    art2_100_lid4_bevelWaarborg true true = true ∧ art2_100_lid4_bevelWaarborg true false = false ∧ art2_100_lid4_bevelWaarborg false true = false := by decide +kernel

/-- **Wordt alleen een verlies weggeboekt, dan krijgt geen schuldeiser een waarborg.** Bij een beleggingsfonds geldt dat alleen voor het intrekken van eigen aandelen die het wettig kreeg. Een schuldeiser moet op tijd komen en zeggen welke waarborg
hij wil. -/
theorem art2_100_welGegrond : let d := Datum.nr ⟨2026, 9, 1⟩; let v : Verminderingsverzet := { aangekondigd := some d }; let g (v : Verminderingsverzet) := v.gegrond (d + 10) true true false false false
    let f : Verminderingsverzet := { v with fonds := some {}, wijze := .eigenAandelenIntrekken, wettigVerkregen := true }
    g v = true ∧ g { v with wegensVerlies := some (100, 100) } = false ∧ g { v with wegensVerlies := some (99, 100) } = true ∧ g f = false ∧ g { f with wettigVerkregen := false } = true ∧ g { f with wijze := .heleSoortIntrekken true } = true ∧
    g { f with fonds := some { inStatuten := false } } = true ∧ g { f with fonds := none } = true ∧ v.gegrond (d + 10) false true false false false = false ∧ v.gegrond (d + 90) true true false false false = false ∧
    v.gegrond (d + 10) true false false false false = false := by decide +kernel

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
  /-- De gegevens van art. 2:392 lid 1 waarvoor aanleiding is, en die zijn toegevoegd (`overigeGegevensCompleet`). -/
  doenZichVoor : List OverigGegeven := []
  overigeGegevens : List OverigGegeven := []
  /-- Een structuurvennootschap stuurt de jaarrekening ook aan de ondernemingsraad. -/
  naarOndernemingsraad : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:101 lid 1 en 2 en 2:102 lid 1: de stukken voldoen. -/
@[artikel "2:101" 1, artikel "2:101" 2, artikel "2:102" 1]
def Jaarstukken.voldoen (j : Jaarstukken) (g : Grootte) (structuurregime : Bool) : Bool :=
  j.terInzageMetAfschrift && j.ondertekendOfReden && (j.metBestuursverslag || !bestuursverslagNodig g j.groepsvrijstelling) && (!structuurregime || j.naarOndernemingsraad) &&
    overigeGegevensCompleet .naamlozeVennootschap g j.groepsvrijstelling j.doenZichVoor j.overigeGegevens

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

/-- **Een structuurvennootschap moet haar ondernemingsraad de cijfers sturen.** Een kleine nv kan zonder bestuursverslag, een grote niet. Een grote nv legt altijd een accountantsverklaring bij, maar meldt nevenvestigingen alleen als zij die heeft; met de
groepsvrijstelling vervalt dat allemaal. -/
theorem art2_101_stukken : let v : List OverigGegeven := [.accountantsverklaring]
    Jaarstukken.voldoen { metBestuursverslag := false } .klein false = true ∧ Jaarstukken.voldoen { metBestuursverslag := false, overigeGegevens := v } .groot false = false ∧
    Jaarstukken.voldoen { metBestuursverslag := false, groepsvrijstelling := true } .groot false = true ∧ Jaarstukken.voldoen { overigeGegevens := v } .groot true = false ∧
    Jaarstukken.voldoen { overigeGegevens := v, naarOndernemingsraad := true } .groot true = true ∧ Jaarstukken.voldoen { overigeGegevens := v } .groot false = true ∧ Jaarstukken.voldoen {} .groot false = false ∧
    Jaarstukken.voldoen { doenZichVoor := [.nevenvestigingen], overigeGegevens := v } .groot false = false ∧ Jaarstukken.voldoen { doenZichVoor := [.nevenvestigingen], overigeGegevens := .nevenvestigingen :: v } .groot false = true ∧
    Jaarstukken.voldoen { ondertekendOfReden := false } .klein false = false ∧ Jaarstukken.voldoen { terInzageMetAfschrift := false } .klein false = false := by decide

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

/-- Een tussentijdse vermogensopstelling (art. 2:105 lid 4). -/
@[artikel "2:105" 4]
structure Vermogensopstelling where
  /-- De dag van de stand van het vermogen. -/
  standOp : Dag
  /-- "in het maatschappelijke verkeer als aanvaardbaar beschouwde waarderingsmethoden". -/
  aanvaardbareMethoden : Bool := true
  /-- De krachtens de wet of de statuten te reserveren bedragen staan erin. -/
  reservesOpgenomen : Bool := true
  /-- Getekend door alle bestuurders, of met de reden waarom een handtekening ontbreekt. -/
  getekendOfReden : Bool := true
  deriving DecidableEq, Repr

/-- Een uitkering aan aandeelhouders of andere winstgerechtigden. -/
@[artikel "2:105" 2, artikel "2:105" 3, artikel "2:105" 4]
inductive Winstuitkering where
  /-- Na de vaststelling van een jaarrekening waaruit blijkt dat het kan. -/
  | naJaarrekening (vastgesteldOp : Dag)
  /-- Tussentijds, dus ook elke uitkering vóór de vaststelling van de jaarrekening: of de statuten het toelaten, en de vermogensopstelling als die er is. -/
  | tussentijds (statutenLatenToe : Bool) (opstelling : Option Vermogensopstelling)
  deriving DecidableEq, Repr

/-- De eerste dag van de derde maand voor de maand van een dag. -/
@[artikel "2:105" 4]
def eersteDagDerdeMaandVoor (d : Dag) : Dag :=
  let x := Kalender.datumVan d
  if 4 ≤ x.maand then Datum.nr ⟨x.jaar, x.maand - 3, 1⟩ else Datum.nr ⟨x.jaar - 1, x.maand + 9, 1⟩

/-- Art. 2:105 lid 4: de opstelling is goed en vers genoeg. `bekend`: de dag waarop het besluit tot uitkering bekend wordt gemaakt. -/
@[artikel "2:105" 4]
def Vermogensopstelling.voldoet (o : Vermogensopstelling) (bekend : Dag) : Bool :=
  o.aanvaardbareMethoden && o.reservesOpgenomen && o.getekendOfReden && decide (eersteDagDerdeMaandVoor bekend ≤ o.standOp ∧ o.standOp ≤ bekend)

/-- Art. 2:105 lid 3 en 4: los van het bedrag mag er worden uitgekeerd: na de vaststelling van de jaarrekening, of tussentijds op grond van de statuten en een goede vermogensopstelling. -/
@[artikel "2:105" 3, artikel "2:105" 4]
def Winstuitkering.heeftGrond (w : Winstuitkering) (bekend : Dag) : Bool := match w with
  | .naJaarrekening op => decide (op ≤ bekend)
  | .tussentijds s o => s && o.any (·.voldoet bekend)

/-- Art. 2:105 lid 2–4: de uitkering is geoorloofd: hooguit wat vrij is, en na de jaarrekening of op grond van een verse vermogensopstelling. -/
@[artikel "2:105" 2, artikel "2:105" 3, artikel "2:105" 4]
def Winstuitkering.geoorloofd (w : Winstuitkering) (v : Vermogensstand) (bedrag : Nat) (bekend : Dag) : Bool := decide (bedrag ≤ v.vrij) && w.heeftGrond bekend

/-- Art. 2:105 lid 4, laatste zin: de opstelling ligt binnen acht dagen na de bekendmaking bij het handelsregister. -/
@[artikel "2:105" 4]
def art2_105_lid4_neergelegd (bekend : Dag) (neergelegd : Option Dag) : Bool := binnenTermijn bekend (.dagen 8) neergelegd

/-- Art. 2:105 lid 8: welk deel van de uitkering "in strijd met het tweede of vierde lid" is. Lid 2 laat uitkeringen toe "voor zover" er genoeg vrij is; na een vastgestelde jaarrekening is dus alleen het meerdere in strijd. Lid 4 laat een
tussentijdse uitkering alleen toe "indien" aan alles is voldaan; anders is zij het helemaal. Vóór de vaststelling (lid 3) is elke uitkering tussentijds. Leeskeuze. Andere lezingen: ook bij strijd met lid 2 moet
alles terug; of: een uitkering vóór de vaststelling is alleen in strijd met lid 3, dat lid 8 niet noemt, en hoeft op grond van lid 8 niet terug. -/
@[artikel "2:105" 2, artikel "2:105" 4, artikel "2:105" 8]
def Winstuitkering.strijdigDeel (w : Winstuitkering) (v : Vermogensstand) (bedrag : Nat) (bekend : Dag) : Nat := match w with
  | .naJaarrekening _ => if w.heeftGrond bekend then bedrag - v.vrij else bedrag
  | .tussentijds .. => if w.geoorloofd v bedrag bekend then 0 else bedrag

/-- Art. 2:105 lid 8: wat een ontvanger terugbetaalt die "wist of behoorde te weten dat de uitkering niet geoorloofd was": van wat hij kreeg hetzelfde deel als van de hele uitkering in strijd was. -/
@[artikel "2:105" 8]
def art2_105_lid8_terug (w : Winstuitkering) (v : Vermogensstand) (bedrag : Nat) (bekend : Dag) (wistOfBehoorde : Bool) (ontvangen : Nat) : Nat :=
  if wistOfBehoorde then ontvangen * w.strijdigDeel v bedrag bekend / bedrag else 0

/-- **Dividend vóór de vaststelling van de jaarrekening is tussentijds dividend: zonder statuten en vermogensopstelling moet alles terug**, ook als er genoeg vrij was. Is er na de jaarrekening meer betaald dan vrij was, dan gaat alleen het meerdere
terug. Wie het niet kon weten, houdt alles. -/
theorem art2_105_teVroeg : let d := Datum.nr ⟨2026, 9, 15⟩; let v : Vermogensstand := ⟨1000, 500, 100⟩; let goed := Winstuitkering.tussentijds true (some { standOp := d })
    (Winstuitkering.tussentijds false none).geoorloofd v 400 d = false ∧ art2_105_lid8_terug (.tussentijds false none) v 400 d true 50 = 50 ∧ art2_105_lid8_terug (.naJaarrekening (d + 1)) v 400 d true 50 = 50 ∧
    art2_105_lid8_terug (.naJaarrekening d) v 400 d true 50 = 0 ∧ art2_105_lid8_terug (.naJaarrekening d) v 500 d true 50 = 10 ∧ art2_105_lid8_terug (.naJaarrekening d) v 500 d false 50 = 0 ∧
    art2_105_lid8_terug goed v 400 d true 50 = 0 ∧ art2_105_lid8_terug goed v 500 d true 50 = 50 := by decide +kernel

/-- **Niemand betaalt meer terug dan hij kreeg, en bij een geoorloofde uitkering niets.** -/
theorem art2_105_lid8_grens (w : Winstuitkering) (v : Vermogensstand) (b o : Nat) (d : Dag) (k : Bool) :
    art2_105_lid8_terug w v b d k o ≤ o ∧ (w.geoorloofd v b d = true → art2_105_lid8_terug w v b d k o = 0) := by
  have h : w.strijdigDeel v b d ≤ b := by cases w <;> simp only [Winstuitkering.strijdigDeel] <;> split <;> omega
  constructor
  · unfold art2_105_lid8_terug
    split
    · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm b o]; exact Nat.mul_le_mul_left o h)
    · exact Nat.zero_le _
  · intro hg
    have h0 : w.strijdigDeel v b d = 0 := by
      cases w with
      | naJaarrekening op =>
        simp only [Winstuitkering.geoorloofd, Bool.and_eq_true, decide_eq_true_eq] at hg
        simp only [Winstuitkering.strijdigDeel, hg.2, ite_true]; omega
      | tussentijds s x => simp only [Winstuitkering.strijdigDeel, hg, ite_true]
    simp [art2_105_lid8_terug, h0]

/-- **Een nv kan niet uitkeren wat zij nodig heeft om haar kapitaal te dekken**, en twee keer hetzelfde uitkeren kan ook niet. -/
theorem art2_105_kapitaal (v : Vermogensstand) (b : Nat) (d : Dag) (hb : 0 < b) (h : (Winstuitkering.naJaarrekening d).geoorloofd v b d = true) :
    (v.gestortEnOpgevraagd + v.verplichteReserves : Int) ≤ (v.na b).eigenVermogen ∧ (Winstuitkering.naJaarrekening d).geoorloofd (v.na v.vrij) b d = false := by
  simp [Winstuitkering.geoorloofd, Winstuitkering.heeftGrond] at h ⊢
  exact ⟨(Vermogensstand.vrij_grens v b hb).1 h, by rw [Vermogensstand.vrij_na]; omega⟩

/-- **Een interim-dividend in september mag op cijfers van 1 juni rusten, niet op die van mei.** De opstelling moet ook deugen: goede methoden, de reserves erin en getekend. -/
theorem art2_105_interim : let d := Datum.nr ⟨2026, 9, 15⟩; let juni := Datum.nr ⟨2026, 6, 1⟩; let v : Vermogensstand := ⟨1000, 500, 100⟩; let mag (s : Bool) (o : Vermogensopstelling) (b : Nat) := (Winstuitkering.tussentijds s (some o)).geoorloofd v b d
    mag true { standOp := juni } 400 = true ∧ mag true { standOp := juni - 1 } 400 = false ∧ mag false { standOp := juni } 400 = false ∧ mag true { standOp := juni, aanvaardbareMethoden := false } 400 = false ∧
    mag true { standOp := juni, reservesOpgenomen := false } 400 = false ∧ mag true { standOp := juni, getekendOfReden := false } 400 = false ∧ mag true { standOp := juni } 401 = false ∧ mag true { standOp := d + 1 } 1 = false ∧ mag true { standOp := d } 1 = true ∧
    (Winstuitkering.tussentijds true none).geoorloofd v 1 d = false ∧
    eersteDagDerdeMaandVoor (Datum.nr ⟨2026, 2, 10⟩) = Datum.nr ⟨2025, 11, 1⟩ ∧ eersteDagDerdeMaandVoor (Datum.nr ⟨2026, 3, 10⟩) = Datum.nr ⟨2025, 12, 1⟩ ∧ eersteDagDerdeMaandVoor (Datum.nr ⟨2026, 4, 10⟩) = Datum.nr ⟨2026, 1, 1⟩ ∧
    (Winstuitkering.naJaarrekening (d + 1)).geoorloofd v 1 d = false ∧ (Winstuitkering.naJaarrekening d).geoorloofd v 1 d = true ∧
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
  /-- Het deel van de winst, in procenten, dat naar anderen dan aandeelhouders gaat. -/
  procentVoorAnderen : Nat := 0
  /-- Eigen aandelen tellen niet mee. -/
  zonderEigen : Bool := false
  /-- Een andere verdeelsleutel dan de verplichte stortingen, per aandeel. -/
  sleutel : Option (List Nat) := none
  deriving DecidableEq, Repr

/-- Art. 2:105 lid 1, 5 en 6: de winst per aandeel: naar wat verplicht is gestort, waarbij eigen aandelen meetellen, voor zover de statuten niet anders bepalen. -/
@[artikel "2:105" 1, artikel "2:105" 5, artikel "2:105" 6]
def Winstregeling.verdeel (r : Winstregeling) (winst : Nat) (as : List Winstaandeel) : List Nat :=
  let gewicht := r.sleutel.getD (as.map (·.verplichtGestort))
  evenredig (winst - winst * r.procentVoorAnderen / 100) ((as.zip gewicht).map fun (a, g) => if r.zonderEigen && a.vanVennootschap then 0 else g)

/-- Art. 2:105 lid 9: geen aandeelhouder wordt "geheel … uitgesloten van het delen in de winst": elk aandeel krijgt iets, en niet alle winst gaat naar anderen. -/
@[artikel "2:105" 9]
def Winstregeling.toegestaan (r : Winstregeling) : Bool := decide (r.procentVoorAnderen < 100) && r.sleutel.all (·.all (0 < ·))

/-- **Wie maar een kwart stortte, krijgt een kwart van het dividend**, tenzij de statuten anders bepalen. Aandelen zonder enig winstrecht kan een nv niet uitgeven. -/
theorem art2_105_kwart : Winstregeling.verdeel {} 1000 [{ verplichtGestort := 100 }, { verplichtGestort := 25 }] = [800, 200] ∧
    Winstregeling.verdeel {} 1000 [{ verplichtGestort := 100 }, { verplichtGestort := 100, vanVennootschap := true }] = [500, 500] ∧
    Winstregeling.verdeel { zonderEigen := true } 1000 [{ verplichtGestort := 100 }, { verplichtGestort := 100, vanVennootschap := true }] = [1000, 0] ∧ Winstregeling.verdeel { procentVoorAnderen := 20 } 1000 [{ verplichtGestort := 1 }] = [800] ∧ Winstregeling.toegestaan { procentVoorAnderen := 99 } = true ∧ Winstregeling.toegestaan { procentVoorAnderen := 100 } = false ∧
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
theorem art2_100_zonderKrant (d : Dag) : ({ aangekondigd := none } : Verminderingsverzet).opTijd d = false ∧ ({ aangekondigd := none } : Verminderingsverzet).vanKracht d = false := by simp [Verminderingsverzet.opTijd, Verminderingsverzet.vanKracht, Verminderingsverzet.nietVanToepassing, Verminderingsverzet.dektVerlies]

end Wetgeving.BurgerlijkWetboek
