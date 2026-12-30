import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Cooperatie

/-!
# Burgerlijk Wetboek Boek 2, titel 4 afdeling 1: de naamloze vennootschap (art. 2:65–2:78a)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Wat een nv is (art. 2:64), staat in `Boek2/Rechtsvormen.lean`. Bedragen zijn hele eurocenten (of guldencenten, waar dat staat).
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Akte, naam en kapitaal (art. 2:65–2:67) -/

/-- De akte van oprichting van een nv. -/
@[artikel "2:65", artikel "2:66" 1, artikel "2:66" 2, artikel "2:66" 3, artikel "2:67" 1]
structure Oprichtingsakte where
  nederlands : Bool := true
  /-- Een van de oprichters liet zich vertegenwoordigen. -/
  metVolmacht : Bool := false
  volmachtSchriftelijk : Bool := false
  /-- De naam begint of eindigt met "Naamloze Vennootschap" of "N.V.". -/
  naamMetNv : Bool := true
  zetelInNederland : Bool := true
  /-- De statuten noemen naam, zetel en doel. -/
  naamZetelDoel : Bool := true
  /-- De statuten noemen het maatschappelijk kapitaal en aantal en bedrag van de aandelen, per soort. -/
  kapitaalEnAandelen : Bool := true
  /-- De akte noemt het geplaatste en gestorte kapitaal, per soort. -/
  geplaatstEnGestort : Bool := true
  /-- De akte noemt van ieder die aandelen neemt de personalia van art. 2:86 lid 2 onder b of c, het aantal, de soort en wat hij stortte. -/
  gegevensNemers : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:65, 2:66 en 2:67 lid 1: de akte voldoet. -/
@[artikel "2:65", artikel "2:66" 1, artikel "2:66" 2, artikel "2:66" 3, artikel "2:67" 1]
def Oprichtingsakte.voldoet (a : Oprichtingsakte) : Bool :=
  a.nederlands && (!a.metVolmacht || a.volmachtSchriftelijk) && a.naamMetNv && a.zetelInNederland && a.naamZetelDoel && a.kapitaalEnAandelen && a.geplaatstEnGestort && a.gegevensNemers

/-- **Een nv kan niet in het Engels of in het Fries worden opgericht**, anders dan een vereniging in Fryslân (art. 2:27 lid 2), en niet met een mondelinge volmacht. Een zetel in Antwerpen
of een naam zonder "N.V." kan ook niet. -/
theorem art2_65_fries (s : Statuten) (h : art2_27_lid4_volledig s = true) : Oprichtingsakte.voldoet { nederlands := false } = false ∧
    (art2_28_statutenInAkte false false false false true true false false s 0).1 = true ∧ Oprichtingsakte.voldoet { metVolmacht := true } = false ∧
    Oprichtingsakte.voldoet { metVolmacht := true, volmachtSchriftelijk := true } = true ∧ Oprichtingsakte.voldoet { zetelInNederland := false } = false ∧
    Oprichtingsakte.voldoet { naamMetNv := false } = false ∧ Oprichtingsakte.voldoet { naamZetelDoel := false } = false ∧ Oprichtingsakte.voldoet { kapitaalEnAandelen := false } = false ∧
    Oprichtingsakte.voldoet { geplaatstEnGestort := false } = false ∧ Oprichtingsakte.voldoet { gegevensNemers := false } = false := by
  simp [Oprichtingsakte.voldoet, art2_28_statutenInAkte, h]

/-- Het kapitaal van een vennootschap, nominaal. -/
@[artikel "2:67" 2, artikel "2:67" 3, artikel "2:67" 4]
structure Vennootschapskapitaal where
  maatschappelijk : Nat
  geplaatst : Nat
  gestort : Nat
  deriving DecidableEq, Repr

/-- Art. 2:67 lid 2 en 3: vijfenveertigduizend euro, in centen. -/
@[artikel "2:67" 2, artikel "2:67" 3]
def art2_67_minimum : Nat := 4500000

/-- Art. 2:67 lid 2: het minimumkapitaal op deze dag. `verhoging`: een hoger bedrag bij algemene maatregel van bestuur met de dag van inwerkingtreding; voor een nv die de dag ervoor al
bestond, geldt het pas achttien maanden na die dag. -/
@[artikel "2:67" 2]
def art2_67_minimumkapitaal (verhoging : Option (Nat × Dag)) (opgericht op : Dag) : Nat :=
  match verhoging with
  | some (bedrag, ingang) => if (if opgericht < ingang then Kalender.maandenLater ingang 18 else ingang) ≤ op then max bedrag art2_67_minimum else art2_67_minimum
  | none => art2_67_minimum

/-- Art. 2:67 lid 2–4: het kapitaal is groot genoeg: het maatschappelijke en geplaatste kapitaal ten minste het minimum, ten minste € 45.000 gestort en een vijfde van het maatschappelijke
kapitaal geplaatst. -/
@[artikel "2:67" 2, artikel "2:67" 3, artikel "2:67" 4]
def Vennootschapskapitaal.voldoet (k : Vennootschapskapitaal) (minimum : Nat) : Bool :=
  decide (minimum ≤ k.maatschappelijk ∧ minimum ≤ k.geplaatst ∧ art2_67_minimum ≤ k.gestort ∧ k.maatschappelijk ≤ 5 * k.geplaatst)

/-- **Met € 45.000 kan een nv een maatschappelijk kapitaal van hooguit € 225.000 hebben.** Een cent meer en er moet meer worden geplaatst; een cent minder gestort en het is te weinig. -/
theorem art2_67_grenzen : let k : Vennootschapskapitaal := ⟨22500000, 4500000, 4500000⟩
    k.voldoet art2_67_minimum = true ∧ ({ k with maatschappelijk := 22500001 } : Vennootschapskapitaal).voldoet art2_67_minimum = false ∧
    ({ k with gestort := 4499999 } : Vennootschapskapitaal).voldoet art2_67_minimum = false ∧ (Vennootschapskapitaal.mk 4499999 4499999 4500000).voldoet art2_67_minimum = false ∧
    k.voldoet 5000000 = false := by decide

/-- **Verhoogt Europa het minimum, dan krijgt een bestaande nv anderhalf jaar.** Een nieuwe moet er meteen aan voldoen. -/
theorem art2_67_verhoging : let ingang := Datum.nr ⟨2027, 1, 1⟩; let v := some (6000000, ingang)
    art2_67_minimumkapitaal v (ingang - 1) (Datum.nr ⟨2028, 6, 30⟩) = 4500000 ∧ art2_67_minimumkapitaal v (ingang - 1) (Datum.nr ⟨2028, 7, 1⟩) = 6000000 ∧
    art2_67_minimumkapitaal v ingang ingang = 6000000 ∧ art2_67_minimumkapitaal none 0 ingang = 4500000 := by decide +kernel

/-! ## Van gulden naar euro (art. 2:67 lid 5 en 2:67a–2:67c) -/

/-- Een bedrag in guldencent, in eurocent afgerond. `koers`: guldens per 100.000 euro, dus 220371. -/
@[artikel "2:67a" 1]
def naarEuro (koers guldencent : Nat) : Nat := (guldencent * 100000 + koers / 2) / koers

/-- Art. 2:67a lid 1, tweede zin: het afgeronde bedrag van een aandeel ligt "ten hoogste 15% hoger of lager" dan het oude bedrag. Bedragen in guldencent en eurocent. -/
@[artikel "2:67a" 1]
def art2_67a_magAfronden (koers guldencent nieuw : Nat) : Bool :=
  let oud := guldencent * 100000
  decide (85 * oud ≤ 100 * (nieuw * koers) ∧ 100 * (nieuw * koers) ≤ 115 * oud)

/-- Wat de omzetting met de reserves doet (art. 2:67a lid 2 en 3). -/
@[artikel "2:67a" 2, artikel "2:67a" 3]
structure Omrekeningsverschil where
  /-- Ten laste van uitkeerbare reserves of die van art. 2:389 of 2:390. -/
  uitReserves : Nat
  /-- De negatieve bijschrijvingsreserve. -/
  negatieveReserve : Nat
  /-- De niet-uitkeerbare reserve van lid 3. -/
  nietUitkeerbaar : Nat
  deriving DecidableEq, Repr

/-- Art. 2:67a lid 2 en 3: is de som van de nieuwe aandelen hoger dan het omgerekende kapitaal, dan komt het verschil uit de reserves en de rest op een negatieve reserve; is zij lager,
dan komt het verschil op een niet-uitkeerbare reserve. -/
@[artikel "2:67a" 2, artikel "2:67a" 3]
def art2_67a_verschil (somAandelen omgerekendKapitaal reserves : Nat) : Omrekeningsverschil :=
  let hoger := somAandelen - omgerekendKapitaal
  ⟨min hoger reserves, hoger - reserves, omgerekendKapitaal - somAandelen⟩

/-- Art. 2:67a lid 2, derde zin: de nv mag winst uitkeren zolang er geen negatieve bijschrijvingsreserve meer openstaat. -/
@[artikel "2:67a" 2]
def Omrekeningsverschil.magUitkeren (v : Omrekeningsverschil) (aangevuld : Nat) : Bool := decide (v.negatieveReserve ≤ aangevuld)

/-- **Een aandeel van ƒ 100 wordt € 45,38, en naar € 50 afronden mag nog net.** Naar € 55 niet meer. Wat de aandeelhouders er zo bij krijgen, moet de vennootschap eerst verdienen voor zij
weer winst uitkeert. -/
theorem art2_67a_honderdGulden : naarEuro 220371 10000 = 4538 ∧ art2_67a_magAfronden 220371 10000 5000 = true ∧ art2_67a_magAfronden 220371 10000 5500 = false ∧
    art2_67a_magAfronden 220371 10000 3900 = true ∧ art2_67a_magAfronden 220371 10000 3800 = false ∧
    art2_67a_verschil 5000 4538 200 = ⟨200, 262, 0⟩ ∧ (art2_67a_verschil 5000 4538 200).magUitkeren 261 = false ∧ (art2_67a_verschil 5000 4538 200).magUitkeren 262 = true ∧
    art2_67a_verschil 4500 4538 200 = ⟨0, 0, 38⟩ ∧ (art2_67a_verschil 4500 4538 200).magUitkeren 0 = true := by decide

/-- **Er raakt bij de omzetting niets kwijt**: oud kapitaal en nieuwe aandelen verschillen precies de bedragen die op of van de reserves gaan. -/
theorem art2_67a_sluit (s k r : Nat) : let v := art2_67a_verschil s k r; s + v.nietUitkeerbaar = k + v.uitReserves + v.negatieveReserve := by
  simp only [art2_67a_verschil]; omega

/-- Art. 2:67b: een andere wijziging van het bedrag van de aandelen is geldig: elke groep aandeelhouders die erop achteruitgaat, keurt haar goed, en wat in geld of vorderingen wordt
toegekend is hooguit een tiende van het gewijzigde nominale bedrag. -/
@[artikel "2:67b"]
def art2_67b_geldig (benadeeldeGroepenAkkoord : List Bool) (toegekendGeld nieuwNominaal : Nat) : Bool :=
  benadeeldeGroepenAkkoord.all id && decide (10 * toegekendGeld ≤ nieuwNominaal)

/-- Art. 2:67 lid 5 en 2:67c: een nv kan haar statuten nog in gulden hebben. Zij moet van vóór 1 januari 2002 zijn en sinds die dag geen bepaling met guldenbedragen hebben gewijzigd: bij zo'n
wijziging gaan alle bedragen in euro. -/
@[artikel "2:67" 5, artikel "2:67c" 2]
def art2_67c_magGulden (ontstaan : Dag) (guldenbepalingGewijzigd : Option Dag) : Bool :=
  let euro := Datum.nr ⟨2002, 1, 1⟩
  decide (ontstaan < euro) && guldenbepalingGewijzigd.all (· ≤ euro)

/-- Art. 2:67c lid 1: zo'n nv mag naar buiten de tegenwaarde in euro noemen, met verwijzing naar het artikel. Rechtsgevolg heeft dat niet. Uitkomst: (gebruik geoorloofd, verandert het
kapitaal). -/
@[artikel "2:67c" 1]
def art2_67c_lid1_tegenwaarde (statutenInGulden verwijstNaarArtikel : Bool) : Bool × Bool := (statutenInGulden && verwijstNaarArtikel, false)

/-- **Een oude nv mag haar guldens houden tot zij aan de bedragen komt.** Een nv van na 2001 kan nooit guldens in de statuten hebben. -/
theorem art2_67c_oudeNv : let oud := Datum.nr ⟨2001, 12, 31⟩
    art2_67c_magGulden oud none = true ∧ art2_67c_magGulden (oud + 1) none = false ∧ art2_67c_magGulden oud (some (Datum.nr ⟨2010, 5, 1⟩)) = false ∧
    art2_67c_magGulden oud (some (Datum.nr ⟨2002, 1, 1⟩)) = true ∧ art2_67c_lid1_tegenwaarde true false = (false, false) ∧ art2_67c_lid1_tegenwaarde true true = (true, false) ∧
    art2_67b_geldig [true, false] 0 100 = false ∧ art2_67b_geldig [true, true] 10 100 = true ∧ art2_67b_geldig [] 11 100 = false := by decide +kernel

/-! ## Inschrijven, en aansprakelijkheid tot dat is gebeurd (art. 2:69) -/

/-- De stand van een nieuwe nv op het moment van een rechtshandeling. -/
@[artikel "2:69" 1, artikel "2:69" 2, artikel "2:69" 3]
structure Startstand where
  /-- Lid 1: ingeschreven in het handelsregister, met een authentiek afschrift van de akte en de aangehechte stukken en een opgave van de oprichtingskosten. -/
  ingeschrevenMetStukken : Bool
  gestort : Nat
  geplaatst : Nat
  /-- Het bij de oprichting voorgeschreven minimumkapitaal. -/
  minimum : Nat := art2_67_minimum
  /-- Lid 3: de inbreng in natura bleek door nieuwe omstandigheden minder waard (art. 2:94a lid 4, laatste zin) en na de accountantsverklaring zijn onverwijld de ontbrekende stortingen
  opgevraagd. -/
  bijstortingOpgevraagd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:69 lid 2 en 3: de bestuurders zijn naast de vennootschap hoofdelijk aansprakelijk voor een handeling die op dat moment is verricht. -/
@[artikel "2:69" 2, artikel "2:69" 3]
def Startstand.bestuurdersAansprakelijk (s : Startstand) : Bool :=
  !s.ingeschrevenMetStukken || (decide (s.gestort < s.minimum ∨ 4 * s.gestort < s.geplaatst) && !s.bijstortingOpgevraagd)

/-- De stukken die de bestuurders bij de eerste inschrijving neerleggen of opgeven (art. 2:69 lid 1). -/
@[artikel "2:69" 1]
def art2_69_lid1_voldaan (ingeschreven afschriftAkte afschriftBijlagen opgaveKosten : Bool) : Bool := ingeschreven && afschriftAkte && afschriftBijlagen && opgaveKosten

/-- **Wie al zaken doet voordat de nv in het register staat, betaalt zelf mee.** Hetzelfde geldt zolang er minder dan € 45.000 of minder dan een kwart van de geplaatste aandelen is gestort.
Bij een tegenvallende inbreng helpt direct bijstorten vragen, bij een gemiste inschrijving niet. -/
theorem art2_69_start : let s : Startstand := { ingeschrevenMetStukken := true, gestort := 4500000, geplaatst := 18000000 }
    s.bestuurdersAansprakelijk = false ∧ ({ s with ingeschrevenMetStukken := art2_69_lid1_voldaan true true true false } : Startstand).bestuurdersAansprakelijk = true ∧
    ({ s with ingeschrevenMetStukken := art2_69_lid1_voldaan true true true true } : Startstand).bestuurdersAansprakelijk = false ∧
    ({ s with ingeschrevenMetStukken := art2_69_lid1_voldaan true false true true } : Startstand).bestuurdersAansprakelijk = true ∧
    ({ s with ingeschrevenMetStukken := art2_69_lid1_voldaan true true false true } : Startstand).bestuurdersAansprakelijk = true ∧
    ({ s with ingeschrevenMetStukken := art2_69_lid1_voldaan false true true true } : Startstand).bestuurdersAansprakelijk = true ∧
    ({ s with gestort := 4499999 } : Startstand).bestuurdersAansprakelijk = true ∧ ({ s with geplaatst := 18000001 } : Startstand).bestuurdersAansprakelijk = true ∧
    ({ s with gestort := 100, bijstortingOpgevraagd := true } : Startstand).bestuurdersAansprakelijk = false ∧
    ({ s with ingeschrevenMetStukken := false, bijstortingOpgevraagd := true } : Startstand).bestuurdersAansprakelijk = true := by decide

/-! ## Omzetten (art. 2:71 en 2:72) -/

/-- Art. 2:71 lid 2: een aandeelhouder heeft recht op schadeloosstelling bij omzetting in een vereniging, coöperatie of onderlinge: hij stemde niet in en vroeg er schriftelijk om binnen een maand
na de mededeling dat hij dat kan. -/
@[artikel "2:71" 2]
def art2_71_schadeloosstelling (nieuw : Rechtsvorm) (ingestemd schriftelijk : Bool) (meegedeeld : Dag) (gevraagd : Option Dag) : Bool :=
  nieuw != .beslotenVennootschap && !ingestemd && schriftelijk && binnenTermijn meegedeeld (.maanden 1) gevraagd

/-- Art. 2:71 lid 1: de aandeelhouder wordt lid, "tenzij hij de schadeloosstelling heeft gevraagd". -/
@[artikel "2:71" 1]
def art2_71_wordtLid (nieuw : Rechtsvorm) (schadeloosstelling : Bool) : Bool :=
  [Rechtsvorm.vereniging, .cooperatie, .onderlingeWaarborgmaatschappij].contains nieuw && !schadeloosstelling

/-- Art. 2:71 lid 2, eerste zin: schuldeisers hebben bij het besluit tot omzetting het verzet van art. 2:100. -/
@[artikel "2:71" 2]
def art2_71_schuldeisersverzet (nieuw : Rechtsvorm) : Bool := nieuw != .beslotenVennootschap

/-- Art. 2:71 lid 3: wie het bedrag bepaalt als partijen het niet eens worden: onafhankelijke deskundigen, op verzoek van een van hen benoemd door de rechtbank bij de machtiging of door de
voorzieningenrechter. Uitkomst: `none` bij overeenstemming; anders of de rechtbank zelf hen benoemt. -/
@[artikel "2:71" 3]
def art2_71_deskundigen (overeenstemming : Bool) (o : OmzettingRechtspersoon) : Option Bool := if overeenstemming then none else some o.machtigingVereist

vereist BurgerlijkWetboek art "2:351" voor art2_71_deskundigen omdat "art. 2:71 lid 3: de werkwijze van de deskundigen"

/-- **Wie geen lid van een coöperatie wil worden, moet dat zelf en op tijd zeggen.** Zwijgt hij een maand na de brief, dan is hij lid. Bij omzetting in een bv blijft hij gewoon aandeelhouder
en is er geen vergoeding. -/
theorem art2_71_stil : let d := Datum.nr ⟨2026, 9, 1⟩
    let vraagt (dag : Option Dag) := art2_71_schadeloosstelling .cooperatie false true d dag
    art2_71_wordtLid .cooperatie (vraagt none) = true ∧ vraagt (some (Datum.nr ⟨2026, 10, 1⟩)) = true ∧ vraagt (some (Datum.nr ⟨2026, 10, 2⟩)) = false ∧
    art2_71_wordtLid .cooperatie (vraagt (some d)) = false ∧ art2_71_schadeloosstelling .cooperatie true true d (some d) = false ∧ art2_71_schadeloosstelling .cooperatie false false d (some d) = false ∧
    art2_71_schadeloosstelling .beslotenVennootschap false true d (some d) = false ∧ art2_71_wordtLid .beslotenVennootschap false = false ∧
    art2_71_schuldeisersverzet .beslotenVennootschap = false ∧ art2_71_schuldeisersverzet .vereniging = true := by decide +kernel

/-- **De rechtbank komt er alleen bij een vereniging of stichting zelf aan te pas** (art. 2:18 lid 4). Bij een coöperatie benoemt de voorzieningenrechter de deskundigen. -/
theorem art2_71_welkeRechter : art2_71_deskundigen false { oud := .naamlozeVennootschap, nieuw := .vereniging } = some true ∧
    art2_71_deskundigen false { oud := .naamlozeVennootschap, nieuw := .cooperatie } = some false ∧ art2_71_deskundigen true { oud := .naamlozeVennootschap, nieuw := .cooperatie } = none := by decide

/-- De verklaring van de accountant bij een omzetting in een nv. -/
@[artikel "2:72" 1, artikel "2:72" 2]
structure Omzettingsverklaring where
  door : Controleur
  /-- De dag waarop het eigen vermogen is gemeten. -/
  peildag : Dag
  eigenVermogen : Int
  /-- Lid 2: wat na die dag en uiterlijk onverwijld na de omzetting nog op aandelen wordt gestort. -/
  nogTeStorten : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 2:72 lid 1 en lid 2 onder a: de verklaring voldoet: van een bevoegde accountant, over een dag binnen vijf maanden voor de omzetting, met genoeg eigen vermogen. `kapitaal`: bij een bv het
gestorte en opgevraagde deel, bij een andere rechtspersoon het gestorte deel volgens de akte. Alleen bij die laatste telt wat nog wordt gestort. -/
@[artikel "2:72" 1, artikel "2:72" 2]
def Omzettingsverklaring.voldoet (v : Omzettingsverklaring) (uitBv : Bool) (kapitaal : Nat) (omzetting : Dag) : Bool :=
  v.door.bevoegd && decide (v.peildag ≤ omzetting ∧ omzetting ≤ Kalender.maandenLater v.peildag 5) &&
    decide ((kapitaal : Int) ≤ v.eigenVermogen + if uitBv then 0 else (v.nogTeStorten : Int))

/-- Art. 2:72 lid 2 onder b en c: de overige stukken: toestemming van elk lid dat moet bijbetalen en, bij een stichting, de rechterlijke machtiging. `volgestortUitReserves`: per lid. -/
@[artikel "2:72" 2]
def art2_72_lid2_stukken (leden : List (Bool × Bool)) (o : OmzettingRechtspersoon) (machtigingAangehecht : Bool) : Bool :=
  leden.all (fun (volgestortUitReserves, toestemming) => volgestortUitReserves || toestemming) && (o.oud != .stichting || (o.machtigingVereist && machtigingAangehecht))

/-- Art. 2:72 lid 3: elk lid wordt aandeelhouder, en de omzetting kan niet doorgaan zolang een lid nog met onmiddellijke ingang kan opzeggen (art. 2:36 lid 4). `meegedeeld`: de dagen waarop het
besluit aan de leden is meegedeeld. -/
@[artikel "2:72" 3]
def art2_72_lid3_kanDoorgaan (meegedeeld : List Dag) (op : Dag) : Bool := !meegedeeld.any fun d => art2_36_onmiddellijk d op false false true

/-- **Zolang één lid nog mag opstappen, wordt de coöperatie geen nv.** Is het besluit op 1 september meegedeeld, dan kan de akte vanaf 2 oktober. -/
theorem art2_72_opzegmaand : let d := Datum.nr ⟨2026, 9, 1⟩
    art2_72_lid3_kanDoorgaan [d - 40, d] (Datum.nr ⟨2026, 10, 1⟩) = false ∧ art2_72_lid3_kanDoorgaan [d - 40, d] (Datum.nr ⟨2026, 10, 2⟩) = true := by decide +kernel

/-- **Een bv met te weinig vermogen kan het gat niet met een belofte dichten, een coöperatie wel**: alleen art. 2:72 lid 2 telt nieuwe stortingen mee. Cijfers van zes maanden oud zijn te oud, en
een boekhouder is geen accountant. -/
theorem art2_72_verklaring : let o := Datum.nr ⟨2026, 9, 1⟩
    let v : Omzettingsverklaring := { door := .registeraccountant, peildag := Datum.nr ⟨2026, 4, 1⟩, eigenVermogen := 4000000, nogTeStorten := 500000 }
    v.voldoet true 4500000 o = false ∧ v.voldoet false 4500000 o = true ∧ v.voldoet false 4500001 o = false ∧ ({ v with peildag := Datum.nr ⟨2026, 3, 31⟩ } : Omzettingsverklaring).voldoet false 4500000 o = false ∧
    ({ v with door := .ander } : Omzettingsverklaring).voldoet false 4500000 o = false ∧ v.voldoet true 4000000 o = true ∧ v.voldoet true 4000000 (v.peildag - 1) = false ∧
    art2_72_lid2_stukken [(true, false), (false, true)] { oud := .cooperatie, nieuw := .naamlozeVennootschap } false = true ∧
    art2_72_lid2_stukken [(true, false), (false, false)] { oud := .cooperatie, nieuw := .naamlozeVennootschap } false = false ∧
    art2_72_lid2_stukken [] { oud := .stichting, nieuw := .naamlozeVennootschap } false = false ∧ art2_72_lid2_stukken [] { oud := .stichting, nieuw := .naamlozeVennootschap } true = true := by
  decide +kernel

/-! ## Ontbinding op verzoek van het openbaar ministerie (art. 2:74) -/

/-- Waarom het openbaar ministerie ontbinding van een nv kan vragen. -/
@[artikel "2:74" 1, artikel "2:74" 2]
inductive OntbindingsgrondNv where
  /-- Lid 1: het doel is door gebrek aan baten niet te bereiken. -/
  | geenBaten
  /-- Lid 1: de werkzaamheid voor het doel is gestaakt. -/
  | gestaakt
  /-- Lid 2: het geplaatste kapitaal of het gestorte deel is kleiner dan het minimum. -/
  | teWeinigKapitaal (k : Vennootschapskapitaal) (minimum : Nat)
  deriving DecidableEq, Repr

/-- Wat de rechtbank met het verzoek doet. -/
@[artikel "2:74" 1, artikel "2:74" 2, artikel "2:74" 3]
inductive OntbindingsbeslissingNv where
  | moetOntbinden | magOntbinden | afwijzen
  deriving DecidableEq, Repr

/-- Art. 2:74: de beslissing. Lid 3: is het verzuim hersteld binnen de termijn die de rechter gaf, of is de nv een bv geworden, dan is er geen grond meer. -/
@[artikel "2:74" 1, artikel "2:74" 2, artikel "2:74" 3]
def OntbindingsgrondNv.beslissing (g : OntbindingsgrondNv) (hersteldOfBvGeworden : Bool) : OntbindingsbeslissingNv :=
  if hersteldOfBvGeworden then .afwijzen else match g with
    | .geenBaten => .moetOntbinden
    | .gestaakt => .magOntbinden
    | .teWeinigKapitaal k m => if k.geplaatst < m || decide (k.gestort < m) then .moetOntbinden else .afwijzen

/-- Art. 2:74 lid 1, laatste zin: het openbaar ministerie meldt zijn voornemen aan de Kamer van Koophandel. -/
@[artikel "2:74" 1]
def art2_74_meldenAanKamer : OntbindingsgrondNv → Bool
  | .teWeinigKapitaal .. => false
  | _ => true

/-- **Een lege nv moet weg, een stilgevallen nv kan blijven.** Te weinig kapitaal is te herstellen, desnoods door een bv te worden. -/
theorem art2_74_leeg (k : Vennootschapskapitaal) : OntbindingsgrondNv.geenBaten.beslissing false = .moetOntbinden ∧ OntbindingsgrondNv.gestaakt.beslissing false = .magOntbinden ∧
    (OntbindingsgrondNv.teWeinigKapitaal k art2_67_minimum).beslissing true = .afwijzen ∧
    (OntbindingsgrondNv.teWeinigKapitaal ⟨5000000, 5000000, 4499999⟩ art2_67_minimum).beslissing false = .moetOntbinden ∧
    (OntbindingsgrondNv.teWeinigKapitaal ⟨5000000, 4499999, 4500000⟩ art2_67_minimum).beslissing false = .moetOntbinden ∧
    (OntbindingsgrondNv.teWeinigKapitaal ⟨4500000, 4500000, 4500000⟩ art2_67_minimum).beslissing false = .afwijzen ∧
    art2_74_meldenAanKamer .geenBaten = true ∧ art2_74_meldenAanKamer (.teWeinigKapitaal k 0) = false := by
  exact ⟨rfl, rfl, rfl, by decide, by decide, by decide, rfl, rfl⟩

/-! ## Naar buiten (art. 2:75, 2:76a, 2:78 en 2:78a) -/

/-- Art. 2:75: het stuk voldoet: volledige naam en woonplaats, behalve in een telegram of reclame, en wie over het kapitaal schrijft, noemt altijd wat is geplaatst en gestort. -/
@[artikel "2:75" 1, artikel "2:75" 2]
def art2_75_voldoet (u : Uiting) (naamEnWoonplaats noemtKapitaal geplaatstEnGestortGenoemd : Bool) : Bool :=
  (!u.volledigeNaam || naamEnWoonplaats) && (!noemtKapitaal || geplaatstEnGestortGenoemd)

/-- **Pronken met een groot maatschappelijk kapitaal mag niet zonder te zeggen hoeveel er echt is**, ook niet in een reclame. De naam mag daar wel korter. -/
theorem art2_75_reclame (n : Bool) : art2_75_voldoet .telegramOfReclame n true false = false ∧ art2_75_voldoet .telegramOfReclame n true true = true ∧
    art2_75_voldoet .geschrift false false false = false ∧ art2_75_voldoet .geschrift true false false = true := by cases n <;> decide

/-- Een nv die een beleggingsmaatschappij met veranderlijk kapitaal wil zijn. -/
@[artikel "2:76a" 1]
structure Beleggingsfonds where
  /-- a: enig doel is gespreid beleggen, zodat de aandeelhouders in de opbrengst delen. -/
  alleenGespreidBeleggen : Bool := true
  /-- b: het bestuur mag volgens de statuten aandelen uitgeven, verwerven en vervreemden. -/
  bestuurHandeltInAandelen : Bool := true
  /-- c: een beheerder heeft een vergunning of verklaring van ondertoezichtstelling. -/
  vergunningBeheerder : Bool := true
  /-- d: de statuten noemen haar zo. -/
  inStatuten : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:76a lid 1: beleggingsmaatschappij met veranderlijk kapitaal. -/
@[artikel "2:76a" 1]
def Beleggingsfonds.veranderlijkKapitaal (b : Beleggingsfonds) : Bool := b.alleenGespreidBeleggen && b.bestuurHandeltInAandelen && b.vergunningBeheerder && b.inStatuten

/-- Art. 2:76a lid 2: opgave aan handelsregister en AFM, en de woorden bij de naam in elk stuk behalve een telegram of reclame. -/
@[artikel "2:76a" 2]
def art2_76a_lid2_voldaan (b : Beleggingsfonds) (opgaveRegister opgaveAfm : Bool) (stukken : List (Uiting × Bool)) : Bool :=
  !b.veranderlijkKapitaal || (opgaveRegister && opgaveAfm && stukken.all fun (u, vermeld) => !u.volledigeNaam || vermeld)

vereist WetOpHetFinancieelToezicht voor Beleggingsfonds.veranderlijkKapitaal omdat "art. 2:76a lid 1 onder c: de vergunning of ondertoezichtstelling van de beheerder"

/-- **Een fonds zonder vergunning van zijn beheerder is een gewone nv**, wat de statuten ook zeggen, en heeft dan de gewone regels voor eigen aandelen. -/
theorem art2_76a_vergunning (b : Beleggingsfonds) : (b.veranderlijkKapitaal = true ↔ b = {}) ∧ art2_76a_lid2_voldaan {} true false [] = false ∧
    art2_76a_lid2_voldaan {} false true [] = false ∧ art2_76a_lid2_voldaan {} true true [(.telegramOfReclame, false), (.geschrift, true)] = true ∧
    art2_76a_lid2_voldaan {} true true [(.geschrift, false)] = false ∧ art2_76a_lid2_voldaan { vergunningBeheerder := false } false false [] = true := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨a, c, d, e⟩ := b; cases a <;> cases c <;> cases d <;> cases e <;> decide

/-- Art. 2:78: noemen de statuten houders van een deel "van het maatschappelijk kapitaal", dan is dat een deel van het geplaatste kapitaal, tenzij de statuten duidelijk het tegendeel zeggen.
`noemer`: het deel is een op `noemer`. -/
@[artikel "2:78"]
def art2_78_haaltDrempel (k : Vennootschapskapitaal) (aandelen noemer : Nat) (statutenAnders : Bool) : Bool :=
  decide ((if statutenAnders then k.maatschappelijk else k.geplaatst) ≤ noemer * aandelen)

/-- **Een tiende van het kapitaal is een tiende van wat er is uitgegeven**, niet van wat er had kunnen worden uitgegeven. -/
theorem art2_78_tiende : let k : Vennootschapskapitaal := ⟨5000, 1000, 1000⟩
    art2_78_haaltDrempel k 100 10 false = true ∧ art2_78_haaltDrempel k 99 10 false = false ∧ art2_78_haaltDrempel k 100 10 true = false ∧ art2_78_haaltDrempel k 500 10 true = true := by decide

/-- Wie in een nv een besluit kan nemen. -/
@[artikel "2:78a"]
inductive Vennootschapsorgaan where
  | algemeneVergadering
  /-- De vergadering van houders van aandelen van een bijzondere soort. -/
  | soortvergadering
  | bestuur | raadVanCommissarissen
  | bestuurEnRaadSamen
  /-- Bijvoorbeeld de ondernemingsraad, een adviescommissie of een bank. -/
  | buitenstaander
  deriving DecidableEq, Repr

/-- Art. 2:78a: een "orgaan van de vennootschap" in art. 2:87, 2:96, 2:96a, 2:101 lid 6 en 2:129. -/
@[artikel "2:78a"]
def Vennootschapsorgaan.orgaan (o : Vennootschapsorgaan) : Bool := o != .buitenstaander

/-- **De houders van preferente aandelen zijn samen een orgaan, de bank en de ondernemingsraad niet.** -/
theorem art2_78a_orgaan (o : Vennootschapsorgaan) : o.orgaan = false ↔ o = .buitenstaander := by cases o <;> decide

/-! ## Grenzen -/

/-- **Bij de omrekening telt elke cent.** Vijftien procent afwijken mag precies, een cent meer niet; bij grote bedragen klopt de koers op alle cijfers. -/
theorem art2_67a_centen : naarEuro 220371 1000000000 = 453780216 ∧ naarEuro 220371 3 = 1 ∧ naarEuro 220371 2 = 1 ∧ naarEuro 220371 1 = 0 ∧ naarEuro 3 1 = 33333 ∧ naarEuro 2 1 = 50000 ∧
    naarEuro 200000 1 = 1 ∧ art2_67a_magAfronden 200000 200 115 = true ∧ art2_67a_magAfronden 200000 200 116 = false ∧ art2_67a_magAfronden 200000 200 85 = true ∧ art2_67a_magAfronden 200000 200 84 = false ∧
    art2_67a_magAfronden 200000 20000 8500 = true ∧ art2_67a_magAfronden 200000 20000 8499 = false := by decide

/-- **Een kapitaal dat precies het minimum is, is genoeg, en een accountant mag op de dag van de omzetting zelf meten.** Een bv met één cent te weinig vermogen haalt het niet. Elk stuk van een fonds moet
kloppen. -/
theorem art2_67_en_72_precies : let v : Omzettingsverklaring := { door := .registeraccountant, peildag := Datum.nr ⟨2026, 9, 1⟩, eigenVermogen := 100 }
    (Vennootschapskapitaal.mk 4500000 4500000 4500000).voldoet art2_67_minimum = true ∧
    v.voldoet true 100 v.peildag = true ∧ v.voldoet true 101 v.peildag = false ∧ art2_76a_lid2_voldaan {} true true [(.geschrift, true), (.geschrift, false)] = false := by decide +kernel

end Wetgeving.BurgerlijkWetboek
