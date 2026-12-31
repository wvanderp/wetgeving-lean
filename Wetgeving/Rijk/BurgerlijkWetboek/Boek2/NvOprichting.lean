import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Cooperatie

/-!
# Burgerlijk Wetboek Boek 2, titel 4 afdeling 1: de naamloze vennootschap (art. 2:65–2:78a)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Wat een nv is (art. 2:64), staat in `Boek2/Rechtsvormen.lean`. Bedragen zijn hele eurocenten (of guldencenten, waar dat staat).
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Akte, naam en kapitaal (art. 2:65–2:67) -/

/-- Wat een akte van een partij kan vermelden (art. 2:86 lid 2 onder b en c). -/
@[artikel "2:86" 2]
inductive Personalia where
  | naam | voornamen | geboortedatum | geboorteplaats | rechtsvorm | woonplaats | adres
  deriving DecidableEq, Repr

/-- Een partij bij een akte van uitgifte of levering, of wie bij de oprichting aandelen neemt. -/
@[artikel "2:86" 2, artikel "2:67" 1]
structure Aktepersoon where
  rechtspersoon : Bool := false
  vermeld : List Personalia :=
    [.naam, .voornamen, .geboortedatum, .geboorteplaats, .rechtsvorm, .woonplaats, .adres]
  deriving DecidableEq, Repr

/-- Art. 2:86 lid 2 onder b en c: de akte noemt van deze persoon alles wat moet. -/
@[artikel "2:86" 2]
def Aktepersoon.volledig (p : Aktepersoon) : Bool :=
  (if p.rechtspersoon then [Personalia.rechtsvorm, .naam, .woonplaats, .adres]
    else [Personalia.naam, .voornamen, .geboortedatum, .geboorteplaats, .woonplaats, .adres]).all p.vermeld.contains

/-- Wat statuten en akte over één soort aandelen vermelden (art. 2:67 lid 1). -/
@[artikel "2:67" 1]
structure Soortvermelding where
  /-- In de statuten: "het aantal en het bedrag". -/
  aantal : Bool := true
  bedrag : Bool := true
  /-- In de akte: het geplaatste kapitaal en "het gestorte deel daarvan". -/
  geplaatst : Bool := true
  gestort : Bool := true
  deriving DecidableEq, Repr

/-- Iemand die bij de oprichting aandelen neemt, en wat de akte over hem vermeldt (art. 2:67 lid 1, laatste zin). -/
@[artikel "2:67" 1]
structure Oprichtingsnemer where
  nummer : Nat := 1
  persoon : Aktepersoon := {}
  aantalAandelen : Bool := true
  soortAandelen : Bool := true
  gestortBedrag : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:67 lid 1, laatste zin: de gegevens van deze nemer zijn compleet. -/
@[artikel "2:67" 1]
def Oprichtingsnemer.volledig (n : Oprichtingsnemer) : Bool :=
  n.persoon.volledig && n.aantalAandelen && n.soortAandelen && n.gestortBedrag

/-- De akte van oprichting van een nv. -/
@[artikel "2:65", artikel "2:66" 1, artikel "2:66" 2, artikel "2:66" 3, artikel "2:67" 1]
structure Oprichtingsakte where
  /-- De oprichters, en wie tekenden, als nummers (art. 2:64 lid 2). -/
  oprichters : List Nat := [1]
  nemers : List Oprichtingsnemer := [{}]
  getekend : List Nat := [1]
  nederlands : Bool := true
  /-- Een van de oprichters liet zich vertegenwoordigen. -/
  metVolmacht : Bool := false
  volmachtSchriftelijk : Bool := false
  /-- "De akte van oprichting moet de statuten … bevatten." -/
  bevatStatuten : Bool := true
  /-- De naam begint of eindigt met "Naamloze Vennootschap" of "N.V.". -/
  naamMetNv : Bool := true
  zetelInNederland : Bool := true
  /-- De statuten noemen naam, zetel en doel. -/
  naamZetelDoel : Bool := true
  /-- De statuten noemen het bedrag van het maatschappelijk kapitaal. -/
  maatschappelijkKapitaal : Bool := true
  /-- Per soort aandelen; zijn er geen soorten, dan één. -/
  soorten : List Soortvermelding := [{}]
  deriving DecidableEq, Repr

/-- Art. 2:64, 2:65, 2:66 en 2:67 lid 1: de akte voldoet. Neemt niemand een aandeel, dan is er geen aandeel "door een ander" (art. 2:64 lid 1). -/
@[artikel "2:64" 1, artikel "2:64" 2, artikel "2:65", artikel "2:66" 1, artikel "2:66" 2, artikel "2:66" 3, artikel "2:67" 1]
def Oprichtingsakte.voldoet (a : Oprichtingsakte) : Bool :=
  akteDoorIederGetekend a.oprichters (a.nemers.map (·.nummer)) a.getekend && a.nederlands &&
    (!a.metVolmacht || a.volmachtSchriftelijk) && a.bevatStatuten && a.naamMetNv && a.zetelInNederland &&
    a.naamZetelDoel && a.maatschappelijkKapitaal && !a.nemers.isEmpty && !a.soorten.isEmpty &&
    a.soorten.all (fun s => s.aantal && s.bedrag && s.geplaatst && s.gestort) && a.nemers.all (·.volledig)

/-- **Een nv kan niet in het Engels of in het Fries worden opgericht**, anders dan een vereniging in Fryslân (art. 2:27 lid 2), en niet met een mondelinge volmacht. Een zetel in Antwerpen
of een naam zonder "N.V." kan ook niet. -/
theorem art2_65_fries (s : Statuten) (h : art2_27_lid4_volledig s = true) : Oprichtingsakte.voldoet { nederlands := false } = false ∧
    (art2_28_statutenInAkte false false false false true true false false s 0).1 = true ∧ Oprichtingsakte.voldoet { metVolmacht := true } = false ∧
    Oprichtingsakte.voldoet { metVolmacht := true, volmachtSchriftelijk := true } = true ∧ Oprichtingsakte.voldoet { zetelInNederland := false } = false ∧
    Oprichtingsakte.voldoet { naamMetNv := false } = false ∧ Oprichtingsakte.voldoet { naamZetelDoel := false } = false ∧
    Oprichtingsakte.voldoet { bevatStatuten := false } = false := by
  refine ⟨by decide, ?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  simp [art2_28_statutenInAkte, h]

/-- **Wie bij de oprichting van een nv aandelen neemt, tekent de akte**, net als iedere oprichter. -/
theorem art2_64_lid2_getekend : Oprichtingsakte.voldoet {} = true ∧ Oprichtingsakte.voldoet { nemers := [{}, { nummer := 2 }] } = false ∧ Oprichtingsakte.voldoet { oprichters := [1, 2] } = false ∧
    Oprichtingsakte.voldoet { nemers := [{}, { nummer := 2 }], getekend := [1, 2] } = true ∧ Oprichtingsakte.voldoet { oprichters := [] } = false := by decide

/-- **Bij gewone en preferente aandelen noemt de akte de bedragen van allebei**, en van iedere nemer de personalia, het
aantal, de soort en wat hij stortte. Van een rechtspersoon hoort de rechtsvorm erin en geen geboortedatum. -/
theorem art2_67_perSoort :
    let zonderDatum : List Personalia := [.naam, .voornamen, .geboorteplaats, .rechtsvorm, .woonplaats, .adres]
    Oprichtingsakte.voldoet { soorten := [{}, {}] } = true ∧ Oprichtingsakte.voldoet { soorten := [] } = false ∧
    Oprichtingsakte.voldoet { soorten := [{}, { aantal := false }] } = false ∧
    Oprichtingsakte.voldoet { soorten := [{}, { bedrag := false }] } = false ∧
    Oprichtingsakte.voldoet { soorten := [{}, { geplaatst := false }] } = false ∧
    Oprichtingsakte.voldoet { soorten := [{}, { gestort := false }] } = false ∧
    Oprichtingsakte.voldoet { maatschappelijkKapitaal := false } = false ∧
    Oprichtingsakte.voldoet { nemers := [{}, { aantalAandelen := false }] } = false ∧
    Oprichtingsakte.voldoet { nemers := [{}, { soortAandelen := false }] } = false ∧
    Oprichtingsakte.voldoet { nemers := [{}, { gestortBedrag := false }] } = false ∧
    Oprichtingsakte.voldoet { nemers := [{ persoon := { vermeld := zonderDatum } }] } = false ∧
    Oprichtingsakte.voldoet { nemers := [{ persoon := { rechtspersoon := true, vermeld := zonderDatum } }] } = true := by
  decide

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
bestond, geldt het "eerst achttien maanden na die dag", en dat is de dag vóór de inwerkingtreding. -/
@[artikel "2:67" 2]
def art2_67_minimumkapitaal (verhoging : Option (Nat × Dag)) (opgericht op : Dag) : Nat :=
  match verhoging with
  | some (bedrag, ingang) => if (if opgericht < ingang then Kalender.maandenLater (ingang - 1) 18 else ingang) ≤ op then max bedrag art2_67_minimum else art2_67_minimum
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
    art2_67_minimumkapitaal v (ingang - 1) (Datum.nr ⟨2028, 6, 29⟩) = 4500000 ∧ art2_67_minimumkapitaal v (ingang - 1) (Datum.nr ⟨2028, 6, 30⟩) = 6000000 ∧
    art2_67_minimumkapitaal v ingang ingang = 6000000 ∧
    (let juli := some (6000000, Datum.nr ⟨2027, 7, 15⟩)
     art2_67_minimumkapitaal juli 0 (Datum.nr ⟨2029, 1, 13⟩) = 4500000 ∧ art2_67_minimumkapitaal juli 0 (Datum.nr ⟨2029, 1, 14⟩) = 6000000) ∧ art2_67_minimumkapitaal none 0 ingang = 4500000 := by decide +kernel

/-! ## Van gulden naar euro (art. 2:67 lid 5 en 2:67a–2:67c) -/

/-- Een bedrag in guldencent, in eurocent afgerond. `koers`: guldens per 100.000 euro, dus 220371. -/
@[artikel "2:67a" 1]
def naarEuro (koers guldencent : Nat) : Nat := (guldencent * 100000 + koers / 2) / koers

/-- Art. 2:67a lid 1, tweede zin: het afgeronde bedrag van een aandeel ligt "ten hoogste 15% hoger of lager" dan het oude bedrag. Bedragen in guldencent en eurocent. -/
@[artikel "2:67a" 1]
def art2_67a_magAfronden (koers guldencent nieuw : Nat) : Bool :=
  let oud := guldencent * 100000
  decide (85 * oud ≤ 100 * (nieuw * koers) ∧ 100 * (nieuw * koers) ≤ 115 * oud)

/-- Een aandeel in een nv met guldens; bedragen in guldencent. -/
@[artikel "2:67a" 1]
structure Guldenaandeel where
  bedrag : Nat
  geplaatst : Bool := true
  gestort : Nat := 0
  /-- Het ronde bedrag in eurocent dat de statuten kiezen; `none`: precies omgerekend. -/
  gekozen : Option Nat := none
  /-- Dat bedrag ligt buiten de vijftien procent, maar elke benadeelde groep keurde het goed (art. 2:67b). -/
  goedgekeurd : Bool := false
  /-- Alleen bij de nv: de uitkomst van `Omrekeningsverschil.geachtVolgestort`: de aandelen worden geacht te zijn volgestort (art. 2:67a lid 2, laatste zin). -/
  geachtVolgestort : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:67a lid 1, eerste en tweede zin: het bedrag van dit aandeel in euro. Een gekozen bedrag telt alleen binnen de vijftien procent, of met de goedkeuring van art. 2:67b. -/
@[artikel "2:67a" 1]
def Guldenaandeel.inEuro (koers : Nat) (a : Guldenaandeel) : Nat := (a.gekozen.filter fun n => a.goedgekeurd || art2_67a_magAfronden koers a.bedrag n).getD (naarEuro koers a.bedrag)

/-- Art. 2:67a lid 1, eerste zin: het gestorte deel van dit aandeel in euro, nooit meer dan het aandeel zelf. -/
@[artikel "2:67a" 1]
def Guldenaandeel.gestortInEuro (koers : Nat) (a : Guldenaandeel) : Nat := if a.geachtVolgestort then a.inEuro koers else min (a.inEuro koers) (naarEuro koers a.gestort)

/-- Art. 2:67a lid 1, derde en vierde zin: het kapitaal in euro is de som van de aandelen in euro: alle voor het
maatschappelijke, de geplaatste voor het geplaatste kapitaal, en het gestorte deel daarvan. -/
@[artikel "2:67a" 1]
def art2_67a_kapitaal (koers : Nat) (aandelen : List Guldenaandeel) : Vennootschapskapitaal :=
  let geplaatst := aandelen.filter (·.geplaatst)
  ⟨(aandelen.map (·.inEuro koers)).sum, (geplaatst.map (·.inEuro koers)).sum, (geplaatst.map (·.gestortInEuro koers)).sum⟩

/-- Art. 2:67a lid 1, laatste zin: de akte vermeldt het geplaatste kapitaal en het gestorte deel daarvan in euro.
`vermeld`: die twee bedragen in de akte. -/
@[artikel "2:67a" 1]
def art2_67a_akteJuist (k : Vennootschapskapitaal) (vermeld : Option (Nat × Nat)) : Bool :=
  vermeld == some (k.geplaatst, k.gestort)

/-- **Afgerond wordt per aandeel, en dan pas opgeteld.** Honderd aandelen van één gulden, waarvan veertig geplaatst en voor
een kwart gestort, zijn € 45, € 18 en € 4,40. Een akte die het hele bedrag in een keer omrekent (€ 18,15), klopt niet. -/
theorem art2_67a_perAandeel :
    let k := art2_67a_kapitaal 220371 (List.replicate 40 { bedrag := 100, gestort := 25 } ++ List.replicate 60 { bedrag := 100, geplaatst := false })
    k = ⟨4500, 1800, 440⟩ ∧ naarEuro 220371 4000 = 1815 ∧ art2_67a_akteJuist k (some (1800, 440)) = true ∧
    art2_67a_akteJuist k (some (1815, 440)) = false ∧ art2_67a_akteJuist k (some (1800, 454)) = false ∧
    art2_67a_akteJuist k none = false := by decide +kernel

/-- **Kiest de vennootschap € 50 voor een aandeel van ƒ 100, dan is haar kapitaal ook € 50**, niet € 45,38. Gestort blijft wat is gestort, tenzij het aandeel wordt geacht te zijn volgestort. Rondt zij naar beneden af, dan is
nooit meer gestort dan het aandeel groot is. -/
theorem art2_67a_rondBedrag : let a : Guldenaandeel := { bedrag := 10000, gestort := 10000, gekozen := some 5000 }
    art2_67a_kapitaal 220371 [a] = ⟨5000, 5000, 4538⟩ ∧ art2_67a_akteJuist (art2_67a_kapitaal 220371 [a]) (some (5000, 4538)) = true ∧
    art2_67a_kapitaal 220371 [{ a with geachtVolgestort := true }] = ⟨5000, 5000, 5000⟩ ∧ art2_67a_kapitaal 220371 [{ a with gekozen := some 4500 }] = ⟨4500, 4500, 4500⟩ ∧
    art2_67a_kapitaal 220371 [{ a with gekozen := none }] = ⟨4538, 4538, 4538⟩ ∧ art2_67a_kapitaal 220371 [{ a with gekozen := some 5219 }] = ⟨4538, 4538, 4538⟩ ∧
    art2_67a_kapitaal 220371 [{ a with gekozen := some 5219, goedgekeurd := true }] = ⟨5219, 5219, 4538⟩ ∧ art2_67a_kapitaal 220371 [{ a with gestort := 2500, gekozen := none }] = ⟨4538, 4538, 1134⟩ := by decide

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

/-- Art. 2:67a lid 2, laatste zin: de aandelen "worden geacht te zijn volgestort" als aan dat lid is voldaan: het verschil
is volgens het lid geboekt en er is niet te vroeg uitgekeerd. Dat lid geldt alleen als de som van de aandelen hoger is dan
het omgerekende kapitaal; bij een lagere som (lid 3) zegt de wet dit niet. -/
@[artikel "2:67a" 2]
def Omrekeningsverschil.geachtVolgestort (nodig geboekt : Omrekeningsverschil) (teVroegUitgekeerd : Bool) : Bool :=
  decide (0 < nodig.uitReserves + nodig.negatieveReserve) && geboekt.uitReserves == nodig.uitReserves &&
    geboekt.negatieveReserve == nodig.negatieveReserve && !teVroegUitgekeerd

/-- Art. 2:67a lid 3, laatste zin: "Artikel 99 is niet van toepassing." De eisen voor kapitaalvermindering gelden dus niet
als het geplaatste kapitaal alleen door de omrekening van lid 1 daalt. -/
@[artikel "2:67a" 3]
def art2_67a_lid3_eisenKapitaalvermindering (oud nieuw : Nat) (doorOmrekening : Bool) : Bool :=
  decide (nieuw < oud) && !doorOmrekening

/-- **Wie het verschil niet boekt of te vroeg winst uitkeert, heeft geen volgestorte aandelen.** Dalen door afronding vraagt
geen besluit tot kapitaalvermindering; dalen om een andere reden wel. -/
theorem art2_67a_volgestort : let v := art2_67a_verschil 5000 4538 200
    v.geachtVolgestort v false = true ∧ v.geachtVolgestort v true = false ∧ v.geachtVolgestort ⟨200, 0, 0⟩ false = false ∧
    v.geachtVolgestort ⟨0, 262, 0⟩ false = false ∧
    (let lager := art2_67a_verschil 4500 4538 200; lager.geachtVolgestort lager false = false) ∧
    (let klein := art2_67a_verschil 4539 4538 200; klein.geachtVolgestort klein false = true) ∧ art2_67a_lid3_eisenKapitaalvermindering 4538 4500 true = false ∧
    art2_67a_lid3_eisenKapitaalvermindering 4538 4500 false = true ∧
    art2_67a_lid3_eisenKapitaalvermindering 4538 4538 false = false := by decide

/-- **Een aandeel van ƒ 100 wordt € 45,38, en afronden naar € 50 mag.** De grens ligt bij € 52,18 en € 38,58. Wat niet uit de reserves kan, moet de vennootschap eerst verdienen voor zij
weer winst uitkeert. -/
theorem art2_67a_honderdGulden : naarEuro 220371 10000 = 4538 ∧ art2_67a_magAfronden 220371 10000 5000 = true ∧ art2_67a_magAfronden 220371 10000 5218 = true ∧ art2_67a_magAfronden 220371 10000 5219 = false ∧
    art2_67a_magAfronden 220371 10000 3858 = true ∧ art2_67a_magAfronden 220371 10000 3857 = false ∧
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

/-- Art. 2:67c lid 1: een nv met guldens in de statuten mag naar buiten de tegenwaarde in euro noemen, "tot ten hoogste twee
cijfers achter de komma" en met verwijzing naar het artikel. Rechtsgevolg heeft dat niet. Uitkomst: (gebruik geoorloofd,
verandert het kapitaal). -/
@[artikel "2:67c" 1]
def art2_67c_lid1_tegenwaarde (statutenInGulden : Bool) (cijfersAchterKomma : Nat) (verwijstNaarArtikel : Bool) : Bool × Bool :=
  (statutenInGulden && decide (cijfersAchterKomma ≤ 2) && verwijstNaarArtikel, false)

/-- Art. 2:67c lid 2: na een wijziging van een bepaling met guldenbedragen gaan alle bedragen in euro, en art. 2:67a en 2:67b
gelden: het nieuwe bedrag van een aandeel ligt binnen de vijftien procent, of de benadeelde groepen keuren het goed. -/
@[artikel "2:67c" 2, artikel "2:67b"]
def art2_67c_lid2_nieuwBedrag (koers guldencent nieuw : Nat) (benadeeldeGroepenAkkoord : List Bool) (toegekendGeld : Nat) : Bool :=
  art2_67a_magAfronden koers guldencent nieuw || art2_67b_geldig benadeeldeGroepenAkkoord toegekendGeld nieuw

/-- **Een oude nv mag haar guldens houden tot zij aan de bedragen komt.** Een nv van na 2001 kan nooit guldens in de statuten hebben. -/
theorem art2_67c_oudeNv : let oud := Datum.nr ⟨2001, 12, 31⟩
    art2_67c_magGulden oud none = true ∧ art2_67c_magGulden (oud + 1) none = false ∧ art2_67c_magGulden oud (some (Datum.nr ⟨2010, 5, 1⟩)) = false ∧
    art2_67c_magGulden oud (some (Datum.nr ⟨2002, 1, 1⟩)) = true ∧ art2_67c_lid1_tegenwaarde true 2 false = (false, false) ∧ art2_67c_lid1_tegenwaarde true 2 true = (true, false) ∧
    art2_67c_lid1_tegenwaarde true 3 true = (false, false) ∧ art2_67c_lid1_tegenwaarde false 2 true = (false, false) ∧
    art2_67c_lid2_nieuwBedrag 220371 10000 5000 [false] 0 = true ∧ art2_67c_lid2_nieuwBedrag 220371 10000 6000 [false] 0 = false ∧
    art2_67c_lid2_nieuwBedrag 220371 10000 6000 [true] 0 = true ∧
    art2_67b_geldig [true, false] 0 100 = false ∧ art2_67b_geldig [true, true] 10 100 = true ∧ art2_67b_geldig [] 11 100 = false := by decide +kernel

/-! ## Inschrijven, en aansprakelijkheid tot dat is gebeurd (art. 2:69) -/

/-- De stand van een nieuwe nv op het moment van een rechtshandeling waardoor zij wordt verbonden. -/
@[artikel "2:69" 1, artikel "2:69" 2, artikel "2:69" 3]
structure Startstand where
  /-- Lid 2 onder a: "de opgave ter eerste inschrijving in het handelsregister" is gedaan. -/
  opgaveGedaan : Bool := true
  /-- Daarbij: het authentieke afschrift van de akte van oprichting. -/
  afschriftAkte : Bool := true
  /-- En de afschriften van de aangehechte stukken en die van art. 2:94a lid 4, laatste zin. -/
  afschriftBijlagen : Bool := true
  /-- Onder b: "het gestorte deel van het kapitaal". -/
  gestort : Nat
  /-- Onder c: "het bij de oprichting geplaatste kapitaal", en wat daarop is gestort. -/
  geplaatstBijOprichting : Nat
  daaropGestort : Nat
  /-- Het bij de oprichting voorgeschreven minimumkapitaal. -/
  minimum : Nat := art2_67_minimum
  /-- Lid 3: art. 2:94a lid 4, laatste zin, is toegepast: na de oprichting bleek de inbreng minder waard. -/
  inbrengOpnieuwBeschreven : Bool := false
  /-- Lid 3: "onverwijld na het afleggen van de accountantsverklaring" zijn de stortingen opgevraagd die nodig zijn voor
  art. 2:67 lid 3 en 2:80 lid 1. -/
  stortingenOnverwijldOpgevraagd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:69 lid 2 en 3: deze bestuurder is naast de vennootschap hoofdelijk aansprakelijk voor een handeling op dat moment.
`tijdensZijnBestuur`: zij is "tijdens hun bestuur" verricht. De kostenopgave van lid 1 telt hier niet mee: onder a noemt alleen
de opgave met "de neer te leggen afschriften". -/
@[artikel "2:69" 2, artikel "2:69" 3]
def Startstand.bestuurdersAansprakelijk (s : Startstand) (tijdensZijnBestuur : Bool) : Bool :=
  tijdensZijnBestuur && (!(s.opgaveGedaan && s.afschriftAkte && s.afschriftBijlagen) ||
    (decide (s.gestort < s.minimum ∨ 4 * s.daaropGestort < s.geplaatstBijOprichting) &&
      !(s.inbrengOpnieuwBeschreven && s.stortingenOnverwijldOpgevraagd)))

/-- Art. 2:69 lid 1: de bestuurders deden wat moet: inschrijven, de afschriften neerleggen en "het totaal van de vastgestelde en
geraamde kosten" van de oprichting opgeven die ten laste van de vennootschap komen. -/
@[artikel "2:69" 1]
def art2_69_lid1_voldaan (ingeschreven afschriftAkte afschriftBijlagen opgaveKosten : Bool) : Bool := ingeschreven && afschriftAkte && afschriftBijlagen && opgaveKosten

/-- **Wie al zaken doet voordat de nv is opgegeven voor het register, betaalt zelf mee.** Hetzelfde geldt zolang er minder dan € 45.000 of minder dan een kwart van de eerste aandelen is
gestort. Bij een tegenvallende inbreng helpt direct bijstorten vragen, bij een gemiste opgave niet. Een vergeten kostenopgave is een overtreding van lid 1 maar maakt niet aansprakelijk, en wie
pas later bestuurder werd, is het ook niet. -/
theorem art2_69_start : let s : Startstand := { gestort := 4500000, geplaatstBijOprichting := 18000000, daaropGestort := 4500000 }
    s.bestuurdersAansprakelijk true = false ∧ art2_69_lid1_voldaan true true true false = false ∧ art2_69_lid1_voldaan true true true true = true ∧
    art2_69_lid1_voldaan false true true true = false ∧ art2_69_lid1_voldaan true false true true = false ∧ art2_69_lid1_voldaan true true false true = false ∧
    ({ s with opgaveGedaan := false } : Startstand).bestuurdersAansprakelijk true = true ∧
    ({ s with opgaveGedaan := false } : Startstand).bestuurdersAansprakelijk false = false ∧
    ({ s with afschriftAkte := false } : Startstand).bestuurdersAansprakelijk true = true ∧
    ({ s with afschriftBijlagen := false } : Startstand).bestuurdersAansprakelijk true = true ∧
    ({ s with gestort := 4499999 } : Startstand).bestuurdersAansprakelijk true = true ∧
    ({ s with geplaatstBijOprichting := 18000001 } : Startstand).bestuurdersAansprakelijk true = true ∧
    ({ s with gestort := 9000000, daaropGestort := 4499999 } : Startstand).bestuurdersAansprakelijk true = true ∧
    ({ s with gestort := 100, inbrengOpnieuwBeschreven := true, stortingenOnverwijldOpgevraagd := true } : Startstand).bestuurdersAansprakelijk true = false ∧
    ({ s with gestort := 100, stortingenOnverwijldOpgevraagd := true } : Startstand).bestuurdersAansprakelijk true = true ∧
    ({ s with gestort := 100, inbrengOpnieuwBeschreven := true } : Startstand).bestuurdersAansprakelijk true = true ∧
    ({ s with opgaveGedaan := false, inbrengOpnieuwBeschreven := true, stortingenOnverwijldOpgevraagd := true } : Startstand).bestuurdersAansprakelijk true = true := by decide

/-! ## Omzetten (art. 2:71 en 2:72) -/

/-- Art. 2:71 lid 2, eerste zin: schuldeisers hebben bij dit besluit tot omzetting het verzet van art. 2:100: altijd, "tenzij de
vennootschap zich omzet in een besloten vennootschap". Een stichting telt dus ook mee. -/
@[artikel "2:71" 2]
def art2_71_schuldeisersverzet (nieuw : Rechtsvorm) : Bool :=
  [Rechtsvorm.vereniging, .stichting, .cooperatie, .onderlingeWaarborgmaatschappij].contains nieuw

/-- Art. 2:71 lid 2 en 2:181 lid 2 en 3: het verzoek komt na het besluit en uiterlijk een maand nadat de vennootschap meedeelde
dat het kan. Zolang zij niets heeft meegedeeld, loopt er geen termijn. -/
@[artikel "2:71" 2, artikel "2:181" 2, artikel "2:181" 3]
def omzettingsverzoekOpTijd (besluit : Dag) (meegedeeld gevraagd : Option Dag) : Bool :=
  gevraagd.any fun g => decide (besluit ≤ g) &&
    meegedeeld.all fun m => decide (g < m) || binnenTermijn m (.maanden 1) (some g)

/-- Art. 2:71 lid 2: een aandeelhouder heeft recht op schadeloosstelling na "zulk een besluit", dus niet bij omzetting in een bv: hij stemde niet in en vroeg er schriftelijk en op tijd om. -/
@[artikel "2:71" 2]
def art2_71_schadeloosstelling (nieuw : Rechtsvorm) (ingestemd schriftelijk : Bool) (besluit : Dag) (meegedeeld gevraagd : Option Dag) : Bool :=
  art2_71_schuldeisersverzet nieuw && !ingestemd && schriftelijk && omzettingsverzoekOpTijd besluit meegedeeld gevraagd

/-- Art. 2:71 lid 1: de aandeelhouder wordt lid, "tenzij hij de schadeloosstelling heeft gevraagd". -/
@[artikel "2:71" 1]
def art2_71_wordtLid (nieuw : Rechtsvorm) (schadeloosstelling : Bool) : Bool :=
  [Rechtsvorm.vereniging, .cooperatie, .onderlingeWaarborgmaatschappij].contains nieuw && !schadeloosstelling

/-- Welke rechter de deskundigen benoemt (art. 2:71 lid 3). -/
@[artikel "2:71" 3]
inductive Deskundigenbenoemer where
  /-- "door de rechtbank bij de machtiging tot omzetting" -/
  | rechtbankBijMachtiging
  /-- "of door de voorzieningenrechter van die rechtbank" -/
  | voorzieningenrechter
  deriving DecidableEq, Repr

/-- Art. 2:71 lid 3: wie de onafhankelijke deskundigen kan benoemen als partijen het niet eens worden en "de meest gerede partij"
het vraagt. De voorzieningenrechter kan het altijd; de rechtbank alleen bij een machtiging die nog moet worden gegeven. -/
@[artikel "2:71" 3]
def art2_71_deskundigen (overeenstemming verzocht : Bool) (o : OmzettingRechtspersoon) : List Deskundigenbenoemer :=
  if overeenstemming || !verzocht then []
  else (if o.machtigingVereist && !o.machtigingVerleend then [.rechtbankBijMachtiging] else []) ++ [.voorzieningenrechter]

/-- **Wie geen lid van een coöperatie wil worden, moet dat zelf en op tijd zeggen.** Zwijgt hij een maand na de brief, dan is hij lid. Heeft de nv niets meegedeeld, of vraagt hij het al voor de
brief, dan is hij niet te laat. Bij omzetting in een bv blijft hij gewoon aandeelhouder en is er geen vergoeding; bij een stichting wel. -/
theorem art2_71_stil : let b := Datum.nr ⟨2026, 8, 20⟩; let d := Datum.nr ⟨2026, 9, 1⟩
    let vraagt (dag : Option Dag) := art2_71_schadeloosstelling .cooperatie false true b (some d) dag
    art2_71_wordtLid .cooperatie (vraagt none) = true ∧ vraagt (some (Datum.nr ⟨2026, 10, 1⟩)) = true ∧ vraagt (some (Datum.nr ⟨2026, 10, 2⟩)) = false ∧
    vraagt (some b) = true ∧ vraagt (some (b - 1)) = false ∧ art2_71_schadeloosstelling .cooperatie false true b none (some (b + 300)) = true ∧
    art2_71_wordtLid .cooperatie (vraagt (some d)) = false ∧ art2_71_schadeloosstelling .cooperatie true true b (some d) (some d) = false ∧ art2_71_schadeloosstelling .cooperatie false false b (some d) (some d) = false ∧
    art2_71_schadeloosstelling .beslotenVennootschap false true b (some d) (some d) = false ∧ art2_71_schadeloosstelling .stichting false true b (some d) (some d) = true ∧
    art2_71_wordtLid .beslotenVennootschap false = false ∧ art2_71_wordtLid .stichting false = false ∧
    art2_71_schuldeisersverzet .beslotenVennootschap = false ∧ art2_71_schuldeisersverzet .vereniging = true := by decide +kernel

/-- **De rechtbank benoemt de deskundigen alleen bij een vereniging of stichting, en alleen samen met de machtiging** (art. 2:18 lid 4). Komt de ruzie over het bedrag later, of gaat het om een
coöperatie, dan is het de voorzieningenrechter. Zonder verzoek benoemt niemand. -/
theorem art2_71_welkeRechter : let v : OmzettingRechtspersoon := { oud := .naamlozeVennootschap, nieuw := .vereniging }
    let c : OmzettingRechtspersoon := { oud := .naamlozeVennootschap, nieuw := .cooperatie }
    art2_71_deskundigen false true v = [.rechtbankBijMachtiging, .voorzieningenrechter] ∧
    art2_71_deskundigen false true { v with machtigingVerleend := true } = [.voorzieningenrechter] ∧
    art2_71_deskundigen false true c = [.voorzieningenrechter] ∧ art2_71_deskundigen true true c = [] ∧
    art2_71_deskundigen false false v = [] := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- De verklaring van de accountant bij een omzetting in een nv. -/
@[artikel "2:72" 1, artikel "2:72" 2]
structure Omzettingsverklaring where
  door : Controleur
  /-- De dag waarop het eigen vermogen is gemeten. -/
  peildag : Dag
  eigenVermogen : Int
  /-- Lid 2: wat na die dag en uiterlijk onverwijld na de omzetting nog op aandelen wordt gestort. -/
  nogTeStorten : Nat := 0
  /-- Zij is "aan de akte van omzetting" gehecht. -/
  aangehecht : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:72 lid 1 en lid 2 onder a: de verklaring voldoet: aan de akte gehecht, van een bevoegde accountant, over een dag binnen vijf maanden voor de omzetting, met genoeg eigen vermogen. `kapitaal`: bij een bv het
gestorte en opgevraagde deel, bij een andere rechtspersoon het gestorte deel volgens de akte. Alleen bij die laatste telt wat nog wordt gestort. -/
@[artikel "2:72" 1, artikel "2:72" 2]
def Omzettingsverklaring.voldoet (v : Omzettingsverklaring) (uitBv : Bool) (kapitaal : Nat) (omzetting : Dag) : Bool :=
  v.door.bevoegd && v.aangehecht && decide (v.peildag ≤ omzetting ∧ omzetting ≤ Kalender.maandenLater v.peildag 5) &&
    decide ((kapitaal : Int) ≤ v.eigenVermogen + if uitBv then 0 else (v.nogTeStorten : Int))

/-- Art. 2:72 lid 2 onder b en c: de overige stukken: schriftelijke toestemming, aan de akte gehecht, van elk lid dat moet bijbetalen en, bij een stichting, de rechterlijke machtiging. `volgestortUitReserves`: per lid. -/
@[artikel "2:72" 2]
def art2_72_lid2_stukken (leden : List (Bool × Bool)) (o : OmzettingRechtspersoon) (machtigingAangehecht : Bool) : Bool :=
  leden.all (fun (volgestortUitReserves, toestemming) => volgestortUitReserves || toestemming) && (o.oud != .stichting || (o.machtigingVereist && machtigingAangehecht))

/-- Art. 2:72 lid 3 en 2:183 lid 2, eerste zin: bij omzetting van een vereniging, coöperatie of onderlinge waarborgmaatschappij
"wordt ieder lid aandeelhouder". Een stichting heeft geen leden. -/
@[artikel "2:72" 3, artikel "2:183" 2]
def art2_72_lid3_wordtAandeelhouder (oud : Rechtsvorm) (lid : Bool) : Bool :=
  [Rechtsvorm.vereniging, .cooperatie, .onderlingeWaarborgmaatschappij].contains oud && lid

/-- Art. 2:72 lid 3, tweede zin: de omzetting kan op deze dag doorgaan. Dat kan niet "zolang een lid nog kan opzeggen op grond van
artikel 36 lid 4". `meegedeeld`: per lid de dag waarop het besluit aan hem is meegedeeld; zonder mededeling moet zijn maand
nog beginnen. -/
@[artikel "2:72" 3]
def art2_72_lid3_kanDoorgaan (meegedeeld : List (Option Dag)) (op : Dag) : Bool :=
  meegedeeld.all fun m => m.any (· ≤ op) && !art2_36_onmiddellijk .omzettingFusieOfSplitsing false none m op

/-- **Zolang één lid nog mag opstappen, wordt de coöperatie geen nv.** Is het besluit op 1 september meegedeeld, dan kan de akte vanaf 2 oktober. Is één lid vergeten, dan kan zij nog niet. -/
theorem art2_72_opzegmaand : let d := Datum.nr ⟨2026, 9, 1⟩; let o := Datum.nr ⟨2026, 10, 2⟩
    art2_72_lid3_kanDoorgaan [some (d - 40), some d] (Datum.nr ⟨2026, 10, 1⟩) = false ∧ art2_72_lid3_kanDoorgaan [some (d - 40), some d] o = true ∧
    art2_72_lid3_kanDoorgaan [some d, none] o = false ∧ art2_72_lid3_kanDoorgaan [some d, some (o + 5)] o = false ∧
    art2_72_lid3_wordtAandeelhouder .cooperatie true = true ∧ art2_72_lid3_wordtAandeelhouder .cooperatie false = false ∧
    art2_72_lid3_wordtAandeelhouder .stichting true = false := by decide +kernel

/-- **Een bv met te weinig vermogen kan het gat niet met een belofte dichten, een coöperatie wel**: alleen art. 2:72 lid 2 telt nieuwe stortingen mee. Cijfers van zes maanden oud zijn te oud, en
een boekhouder is geen accountant. -/
theorem art2_72_verklaring : let o := Datum.nr ⟨2026, 9, 1⟩
    let v : Omzettingsverklaring := { door := .registeraccountant, peildag := Datum.nr ⟨2026, 4, 1⟩, eigenVermogen := 4000000, nogTeStorten := 500000 }
    v.voldoet true 4500000 o = false ∧ v.voldoet false 4500000 o = true ∧ v.voldoet false 4500001 o = false ∧ ({ v with peildag := Datum.nr ⟨2026, 3, 31⟩ } : Omzettingsverklaring).voldoet false 4500000 o = false ∧
    ({ v with door := .ander } : Omzettingsverklaring).voldoet false 4500000 o = false ∧ ({ v with aangehecht := false } : Omzettingsverklaring).voldoet false 4500000 o = false ∧ v.voldoet true 4000000 o = true ∧ v.voldoet true 4000000 (v.peildag - 1) = false ∧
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

/-- Wat de nv deed om ontbinding te voorkomen (art. 2:74 lid 3). -/
@[artikel "2:74" 3]
inductive Ontbindingsherstel where
  | verzuimHersteld
  /-- Zij is een bv geworden. -/
  | omgezetInBv
  deriving DecidableEq, Repr

/-- Art. 2:74 lid 3: dit herstel neemt deze grond weg. Een bv heeft geen minimumkapitaal, maar een bv zonder baten of
werkzaamheid blijft ontbindbaar (art. 2:185 lid 1); dan helpt alleen herstel. De tekst is ruimer: lid 3 noemt "zich om te
zetten in een besloten vennootschap" zonder onderscheid naar de grond. -/
@[artikel "2:74" 3]
def OntbindingsgrondNv.verholpen : OntbindingsgrondNv → Ontbindingsherstel → Bool
  | _, .verzuimHersteld | .teWeinigKapitaal .., .omgezetInBv => true
  | _, .omgezetInBv => false

/-- Art. 2:74: de beslissing op een verzoek van het openbaar ministerie. Lid 3: de rechter kan een termijn geven; wat uiterlijk
op de laatste dag daarvan (`termijn`) is verholpen, telt. Gaf hij geen termijn, dan telt elk herstel vóór de beslissing: er is
dan geen grond meer. -/
@[artikel "2:74" 1, artikel "2:74" 2, artikel "2:74" 3]
def OntbindingsgrondNv.beslissing (g : OntbindingsgrondNv) (termijn : Option Dag) (herstel : Option (Ontbindingsherstel × Dag)) : OntbindingsbeslissingNv :=
  if herstel.any fun (h, op) => g.verholpen h && termijn.all (op ≤ ·) then .afwijzen else match g with
    | .geenBaten => .moetOntbinden
    | .gestaakt => .magOntbinden
    | .teWeinigKapitaal k m => if k.geplaatst < m || decide (k.gestort < m) then .moetOntbinden else .afwijzen

/-- Art. 2:74 lid 1, laatste zin: het openbaar ministerie meldt zijn voornemen aan de Kamer van Koophandel. Gelezen als een plicht
voor de gronden van lid 1, waarin de zin staat. De andere lezing: "een verzoek tot ontbinding" is ook dat van lid 2. -/
@[artikel "2:74" 1]
def art2_74_meldenAanKamer : OntbindingsgrondNv → Bool
  | .teWeinigKapitaal .. => false
  | _ => true

/-- **Een lege nv moet weg, een stilgevallen nv kan blijven.** Te weinig kapitaal is te herstellen, desnoods door een bv te worden; dat laatste helpt een nv zonder baten niet. Na de termijn van de
rechter is het te laat. -/
theorem art2_74_leeg (k : Vennootschapskapitaal) (t : Dag) : OntbindingsgrondNv.geenBaten.beslissing none none = .moetOntbinden ∧ OntbindingsgrondNv.gestaakt.beslissing none none = .magOntbinden ∧
    (OntbindingsgrondNv.teWeinigKapitaal ⟨5000000, 5000000, 4499999⟩ art2_67_minimum).beslissing none none = .moetOntbinden ∧
    (OntbindingsgrondNv.teWeinigKapitaal ⟨5000000, 4499999, 4500000⟩ art2_67_minimum).beslissing none none = .moetOntbinden ∧
    (OntbindingsgrondNv.teWeinigKapitaal ⟨4500000, 4500000, 4500000⟩ art2_67_minimum).beslissing none none = .afwijzen ∧
    art2_74_meldenAanKamer .geenBaten = true ∧ art2_74_meldenAanKamer (.teWeinigKapitaal k 0) = false ∧
    (OntbindingsgrondNv.teWeinigKapitaal k art2_67_minimum).beslissing (some t) (some (.omgezetInBv, t)) = .afwijzen ∧
    (OntbindingsgrondNv.teWeinigKapitaal k art2_67_minimum).beslissing (some t) (some (.verzuimHersteld, t)) = .afwijzen ∧
    (OntbindingsgrondNv.teWeinigKapitaal ⟨1, 1, 1⟩ art2_67_minimum).beslissing (some t) (some (.omgezetInBv, t + 1)) = .moetOntbinden ∧
    OntbindingsgrondNv.geenBaten.beslissing (some t) (some (.omgezetInBv, t)) = .moetOntbinden ∧
    OntbindingsgrondNv.gestaakt.beslissing (some t) (some (.omgezetInBv, t)) = .magOntbinden ∧
    OntbindingsgrondNv.geenBaten.beslissing (some t) (some (.verzuimHersteld, t)) = .afwijzen ∧
    (OntbindingsgrondNv.teWeinigKapitaal k art2_67_minimum).beslissing none (some (.omgezetInBv, t)) = .afwijzen := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [OntbindingsgrondNv.beslissing, OntbindingsgrondNv.verholpen, art2_67_minimum]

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

/-- **Een fonds zonder vergunning van zijn beheerder is een gewone nv**, wat de statuten ook zeggen, en hoeft de woorden van lid 2 niet te voeren. -/
theorem art2_76a_vergunning (b : Beleggingsfonds) : (b.veranderlijkKapitaal = true ↔ b = {}) ∧ art2_76a_lid2_voldaan {} true false [] = false ∧
    art2_76a_lid2_voldaan {} false true [] = false ∧ art2_76a_lid2_voldaan {} true true [(.telegramOfReclame, false), (.geschrift, true)] = true ∧
    art2_76a_lid2_voldaan {} true true [(.geschrift, false)] = false ∧ art2_76a_lid2_voldaan { vergunningBeheerder := false } false false [] = true := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨a, c, d, e⟩ := b; cases a <;> cases c <;> cases d <;> cases e <;> decide

/-- Art. 2:78: noemen de statuten houders van een deel "van het maatschappelijk kapitaal", dan is dat een deel van het geplaatste kapitaal, tenzij de statuten duidelijk het tegendeel zeggen.
Het deel is `teller` op `noemer`. -/
@[artikel "2:78"]
def art2_78_haaltDrempel (k : Vennootschapskapitaal) (aandelen noemer : Nat) (statutenAnders : Bool) (teller : Nat := 1) : Bool :=
  decide (teller * (if statutenAnders then k.maatschappelijk else k.geplaatst) ≤ noemer * aandelen)

/-- **Een tiende van het kapitaal is een tiende van wat er is uitgegeven**, niet van wat er had kunnen worden uitgegeven. -/
theorem art2_78_tiende : let k : Vennootschapskapitaal := ⟨5000, 1000, 1000⟩
    art2_78_haaltDrempel k 100 10 false = true ∧ art2_78_haaltDrempel k 99 10 false = false ∧ art2_78_haaltDrempel k 100 10 true = false ∧ art2_78_haaltDrempel k 500 10 true = true ∧
    art2_78_haaltDrempel k 666 3 false 2 = false ∧ art2_78_haaltDrempel k 667 3 false 2 = true := by decide

/-- Wie in een nv een besluit kan nemen. -/
@[artikel "2:78a"]
inductive Vennootschapsorgaan where
  | algemeneVergadering
  /-- De vergadering van houders van aandelen van een bijzondere soort. Bij de bv ook die van een bepaalde aanduiding, zoals een letter (art. 2:189a); een nv kent zulke aandelen niet. `soort`: welke, als nummer. -/
  | soortvergadering (soort : Nat := 0)
  | bestuur | raadVanCommissarissen
  | bestuurEnRaadSamen
  /-- Bijvoorbeeld de ondernemingsraad, een adviescommissie of een bank. -/
  | buitenstaander
  deriving DecidableEq, Repr

/-- Het is de vergadering van houders van een soort (of bij de bv een aanduiding), welke dan ook. -/
@[artikel "2:78a", artikel "2:189a"]
def Vennootschapsorgaan.isSoortvergadering : Vennootschapsorgaan → Bool
  | .soortvergadering _ => true
  | _ => false

/-- Art. 2:78a: een "orgaan van de vennootschap" in art. 2:87, 2:96, 2:96a, 2:101 lid 6 en 2:129, en volgens art. 2:189a in art. 2:192, 2:197 lid 3, 2:198 lid 3, 2:206, 2:210 lid 7,
2:216 lid 1, 2:227 lid 2, 2:239 en 2:244. -/
@[artikel "2:78a"]
def Vennootschapsorgaan.orgaan (o : Vennootschapsorgaan) : Bool := o != .buitenstaander

/-- **De houders van preferente aandelen zijn samen een orgaan, de bank en de ondernemingsraad niet.** -/
theorem art2_78a_orgaan (o : Vennootschapsorgaan) : o.orgaan = false ↔ o = .buitenstaander := by cases o <;> simp [Vennootschapsorgaan.orgaan]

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
