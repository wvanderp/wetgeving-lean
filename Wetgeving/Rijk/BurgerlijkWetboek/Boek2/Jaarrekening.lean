import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Rechtsvormen

/-!
# Burgerlijk Wetboek Boek 2, titel 9: de jaarrekening en de accountant

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Uitgewerkt zijn art. 2:360 lid 1 en 3, 2:361 lid 1 en 2, 2:362 lid 6, 2:392 lid 1 en 5, 2:393 lid 1 en 5–7, 2:396 lid 1 en 7, 2:397 lid 1, 2:398 lid 1 en 7,
2:403 lid 3 en 2:405 lid 1. De microrechtspersoon en het meetellen van groepsmaatschappijen staan in ConsolidatieEnMicro.lean. Bedragen zijn hele euro's.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Twee jaar op rij -/

/-- De regel uit art. 2:360 lid 3, 2:396 lid 1 en 2:397 lid 1: iets gaat gelden na "twee opeenvolgende" jaren, en houdt pas op als het twee jaar achter elkaar niet
meer zo is ("zonder onderbreking nadien"). De oudste uitkomst staat vooraan. -/
def tweeJaarOpRij (stand : Bool) : List Bool → Bool
  | a :: b :: rest => tweeJaarOpRij (if a == b then a else stand) (b :: rest)
  | _ => stand

/-- **Eén uitschieter verandert niets.** Pas het tweede jaar op rij telt. -/
theorem tweeJaarOpRij_uitschieter (s : Bool) : tweeJaarOpRij s [s, !s, s] = s ∧ tweeJaarOpRij s [s, !s] = s ∧ tweeJaarOpRij s [s, !s, !s] = !s := by
  cases s <;> decide

/-! ## Klein, middelgroot en groot (art. 2:396–2:398) -/

/-- De cijfers op één balansdatum. -/
@[artikel "2:396" 1, artikel "2:397" 1]
structure Jaarcijfers where
  /-- De waarde van de activa. -/
  activa : Nat
  nettoOmzet : Nat
  /-- Het gemiddelde aantal werknemers over het boekjaar. -/
  werknemers : Nat
  deriving DecidableEq, Repr

/-- "twee of drie van de volgende vereisten": hooguit deze activa, hooguit deze omzet en minder dan dit aantal werknemers. -/
@[artikel "2:396" 1, artikel "2:397" 1]
def Jaarcijfers.voldoet (j : Jaarcijfers) (activa omzet werknemers : Nat) : Bool :=
  decide (2 ≤ [decide (j.activa ≤ activa), decide (j.nettoOmzet ≤ omzet), decide (j.werknemers < werknemers)].count true)

/-- Art. 2:396 lid 1 onder b: de omzetgrens voor een kleine rechtspersoon. Art. 2:360 lid 3 rekent met de helft. -/
@[artikel "2:396" 1]
def art2_396_omzetgrens : Nat := 15000000

/-- Art. 2:396 lid 1: klein in dit jaar. -/
@[artikel "2:396" 1]
def Jaarcijfers.klein (j : Jaarcijfers) : Bool := j.voldoet 7500000 art2_396_omzetgrens 50

/-- Art. 2:397 lid 1: hooguit middelgroot in dit jaar. -/
@[artikel "2:397" 1]
def Jaarcijfers.hooguitMiddelgroot (j : Jaarcijfers) : Bool := j.voldoet 25000000 50000000 250

/-- Hoe streng titel 9 voor een rechtspersoon is. -/
@[artikel "2:396", artikel "2:397"]
inductive Grootte where
  | klein | middelgroot | groot
  deriving DecidableEq, Repr

/-- Art. 2:396 lid 1, 2:397 lid 1 en 2:398 lid 1 en 7: de grootte volgens de cijfers van de opeenvolgende jaren, het oudste vooraan. In de eerste twee boekjaren telt
de eerste balansdatum. Een organisatie van openbaar belang, zoals een beursfonds of bank, is altijd groot. -/
@[artikel "2:396" 1, artikel "2:397" 1, artikel "2:398" 1, artikel "2:398" 7]
def rechtspersoonGrootte (openbaarBelang : Bool) (jaren : List Jaarcijfers) : Grootte :=
  let geldt (p : Jaarcijfers → Bool) := tweeJaarOpRij ((jaren.head?.map p).getD false) (jaren.map p)
  if openbaarBelang then .groot else if geldt (·.klein) then .klein else if geldt (·.hooguitMiddelgroot) then .middelgroot else .groot

/-- **Wat klein is, blijft ook onder de grenzen van middelgroot.** -/
theorem klein_ookMiddelgroot (j : Jaarcijfers) (h : j.klein = true) : j.hooguitMiddelgroot = true := by
  have e1 : j.activa ≤ 7500000 → j.activa ≤ 25000000 := by omega
  have e2 : j.nettoOmzet ≤ 15000000 → j.nettoOmzet ≤ 50000000 := by omega
  have e3 : j.werknemers < 50 → j.werknemers < 250 := by omega
  simp only [Jaarcijfers.klein, Jaarcijfers.hooguitMiddelgroot, Jaarcijfers.voldoet, art2_396_omzetgrens] at h ⊢
  by_cases a : j.activa ≤ 7500000 <;> by_cases b : j.nettoOmzet ≤ 15000000 <;> by_cases c : j.werknemers < 50 <;>
    by_cases a' : j.activa ≤ 25000000 <;> by_cases b' : j.nettoOmzet ≤ 50000000 <;> by_cases c' : j.werknemers < 250 <;> simp_all

/-- **De grenzen zelf.** Met precies € 7,5 miljoen aan activa en € 15 miljoen omzet ben je klein; één euro meer op een van beide met vijftig werknemers en je bent het
niet. Bij het aantal werknemers valt de grens er net buiten. -/
theorem klein_grenzen : (Jaarcijfers.mk 7500000 15000000 50).klein = true ∧ (Jaarcijfers.mk 7500001 15000000 50).klein = false ∧
    (Jaarcijfers.mk 7500000 15000001 50).klein = false ∧ (Jaarcijfers.mk 7500001 15000000 49).klein = true ∧
    (Jaarcijfers.mk 25000000 50000000 250).hooguitMiddelgroot = true ∧ (Jaarcijfers.mk 25000001 50000000 250).hooguitMiddelgroot = false ∧
    (Jaarcijfers.mk 25000000 50000001 250).hooguitMiddelgroot = false ∧ (Jaarcijfers.mk 25000001 50000000 249).hooguitMiddelgroot = true := by decide

/-- **Een klein bedrijf met één topjaar blijft klein; na twee topjaren is het groot.** Een beursfonds is ook met de kleinste cijfers groot. -/
theorem grootte_topjaar : let klein : Jaarcijfers := ⟨1000000, 2000000, 10⟩; let groot : Jaarcijfers := ⟨30000000, 60000000, 300⟩
    rechtspersoonGrootte false [klein, groot] = .klein ∧ rechtspersoonGrootte false [klein, groot, groot] = .groot ∧
    rechtspersoonGrootte false [klein, groot, klein] = .klein ∧ rechtspersoonGrootte true [klein, klein] = .groot := by decide

/-! ## Voor wie titel 9 geldt (art. 2:360) -/

/-- De feiten over een stichting of vereniging met een onderneming (art. 2:360 lid 3). -/
@[artikel "2:360" 3]
structure Ondernemingsfeiten where
  /-- Zij houdt een onderneming in stand die in het handelsregister moet staan. -/
  inHandelsregister : Bool := false
  /-- De netto-omzet van die ondernemingen per boekjaar, het oudste vooraan. -/
  omzetten : List Nat := []
  /-- De wet eist al een gelijkwaardige verantwoording en die is openbaar. -/
  andereOpenbareVerantwoording : Bool := false
  /-- Lid 1, tweede zin: zij is een bank (art. 2:415), betaalinstelling of elektronischgeldinstelling; dan geldt titel 9 "Ongeacht hun rechtsvorm". -/
  bankOfBetaalinstelling : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:360 lid 1 en 3: titel 9 (jaarrekening en bestuursverslag) geldt. Bij een stichting of vereniging pas bij twee jaar op rij minstens de helft van de omzetgrens
van art. 2:396, of als zij een bank of betaalinstelling is. De personenvennootschap van lid 2, met alleen buitenlandse kapitaalvennootschappen als vennoot, en een bank in de vorm van een personenvennootschap vallen buiten dit model. -/
@[artikel "2:360" 1, artikel "2:360" 3]
def art2_360_titel9 (f : Ondernemingsfeiten) : Rechtsvorm → Bool
  | .cooperatie | .onderlingeWaarborgmaatschappij | .naamlozeVennootschap | .beslotenVennootschap => true
  | .stichting | .vereniging => f.bankOfBetaalinstelling || (f.inHandelsregister && !f.andereOpenbareVerantwoording &&
      tweeJaarOpRij false (f.omzetten.map fun o => decide (art2_396_omzetgrens ≤ 2 * o)))
  | .personenvennootschap | .natuurlijkPersoon => false

/-- **Zonder rechtspersoonlijkheid geen jaarrekening volgens titel 9**, afgezien van lid 2. -/
theorem art2_360_alleenRechtspersonen (f : Ondernemingsfeiten) (r : Rechtsvorm) (h : art2_360_titel9 f r = true) : art2_3_rechtspersoon r = true := by
  cases r <;> simp_all [art2_360_titel9, art2_3_rechtspersoon]

/-- **Een stichting met één jaar van € 7,5 miljoen omzet hoeft nog niets, na het tweede jaar wel.** Een bv moet het altijd, ook zonder omzet. -/
theorem art2_360_stichting : art2_360_titel9 { inHandelsregister := true, omzetten := [7500000] } .stichting = false ∧
    art2_360_titel9 { inHandelsregister := true, omzetten := [7500000, 7500000] } .stichting = true ∧
    art2_360_titel9 { inHandelsregister := true, omzetten := [7499999, 7500000] } .stichting = false ∧
    art2_360_titel9 {} .beslotenVennootschap = true ∧ art2_360_titel9 { bankOfBetaalinstelling := true } .stichting = true ∧ art2_360_titel9 {} .stichting = false := by decide

/-! ## Wat er in staat (art. 2:361, 2:362, 2:392 en 2:405) -/

/-- De stukken waaruit een jaarrekening bestaat. -/
@[artikel "2:361" 1, artikel "2:361" 2]
inductive Jaarrekeningstuk where
  | balans | winstEnVerliesrekening
  /-- Lid 2: bij een coöperatie, stichting of vereniging in plaats van de winst- en verliesrekening. -/
  | exploitatierekening
  | toelichting
  | geconsolideerdeJaarrekening
  deriving DecidableEq, Repr

/-- Art. 2:361 lid 1 en 2: de onderdelen. `exploitatieBeter`: het inzicht van art. 2:362 lid 1 is met een exploitatierekening gediend. -/
@[artikel "2:361" 1, artikel "2:361" 2]
def art2_361_jaarrekening (r : Rechtsvorm) (exploitatieBeter steltGeconsolideerdeOp : Bool) : List Jaarrekeningstuk :=
  [.balans, if exploitatieBeter && [Rechtsvorm.cooperatie, .stichting, .vereniging].contains r then .exploitatierekening else .winstEnVerliesrekening, .toelichting] ++
    if steltGeconsolideerdeOp then [.geconsolideerdeJaarrekening] else []

/-- **Een bv houdt een winst- en verliesrekening, een stichting kan haar inruilen.** Een balans met toelichting is er altijd. -/
theorem art2_361_ruil (r : Rechtsvorm) (e c : Bool) : (art2_361_jaarrekening .beslotenVennootschap e c).contains .winstEnVerliesrekening = true ∧
    (art2_361_jaarrekening .stichting true c).contains .winstEnVerliesrekening = false ∧
    (art2_361_jaarrekening r e c).contains .balans = true ∧ (art2_361_jaarrekening r e c).contains .toelichting = true := by
  cases r <;> cases e <;> cases c <;> decide

/-- Wat er moet gebeuren als later blijkt dat de jaarrekening "in ernstige mate tekortschiet" (art. 2:362 lid 6, tweede en derde zin). -/
@[artikel "2:362" 6]
inductive Herstelplicht where
  /-- Bericht aan de leden of aandeelhouders, onverwijld. -/
  | berichtLedenOfAandeelhouders
  /-- Een mededeling bij het handelsregister. -/
  | mededelingHandelsregister
  /-- Met een accountantsverklaring, als de jaarrekening was onderzocht. -/
  | accountantsverklaring
  deriving DecidableEq, Repr

/-- Art. 2:362 lid 6: de plichten. Een beursfonds dat de mededeling aan de AFM stuurde, hoeft haar niet meer bij het handelsregister te deponeren. -/
@[artikel "2:362" 6]
def art2_362_lid6_plichten (ernstigTekort wasOnderzocht aanAfmGestuurd : Bool) : List Herstelplicht :=
  if !ernstigTekort then [] else
    .berichtLedenOfAandeelhouders :: (if aanAfmGestuurd then [] else [.mededelingHandelsregister]) ++ if wasOnderzocht then [.accountantsverklaring] else []

/-- De overige gegevens bij de jaarrekening (art. 2:392 lid 1). -/
@[artikel "2:392" 1]
inductive OverigGegeven where
  /-- a: de accountantsverklaring, of waarom zij ontbreekt. -/
  | accountantsverklaring
  /-- b: de statutaire regels over de winst. -/
  | winstbestemming
  /-- c: de afwijkende bijdrage in een tekort bij een coöperatie of onderlinge. -/
  | bijdrageInTekort
  /-- d: wie een bijzonder statutair recht op zeggenschap heeft. -/
  | bijzondereZeggenschap
  /-- e: aandelen zonder stem of met weinig winstrecht. -/
  | stemrechtlozeAandelen
  /-- f: nevenvestigingen. -/
  | nevenvestigingen
  deriving DecidableEq, Repr

/-- Art. 2:392 lid 1 en 5 en 2:396 lid 7: moet dit gegeven erbij, als het zich voordoet? Bij een kleine rechtspersoon hoeft niets, bij een stichting of vereniging
hoeven de regels over de winst niet. -/
@[artikel "2:392" 1, artikel "2:392" 5, artikel "2:396" 7]
def OverigGegeven.verplicht (r : Rechtsvorm) (g : Grootte) (o : OverigGegeven) : Bool :=
  g != .klein && !(o == .winstbestemming && [Rechtsvorm.stichting, .vereniging].contains r)

/-- Art. 2:403 lid 3: voor een rechtspersoon die de groepsvrijstelling van lid 1 gebruikt, "gelden de artikelen 391 tot en met 394 niet".
Uitkomst: dit artikel van titel 9 geldt, wat die vrijstelling betreft. -/
@[artikel "2:403" 3]
def art2_403_lid3_geldt (groepsvrijstelling : Bool) (nummer : Nat) : Bool := !(groepsvrijstelling && decide (391 ≤ nummer ∧ nummer ≤ 394))

/-- Art. 2:396 lid 7 en 2:403 lid 3: er moet een bestuursverslag (art. 2:391) zijn: niet bij een kleine rechtspersoon en niet met de
groepsvrijstelling. -/
@[artikel "2:396" 7, artikel "2:403" 3]
def bestuursverslagNodig (g : Grootte) (groepsvrijstelling : Bool) : Bool := g != .klein && art2_403_lid3_geldt groepsvrijstelling 391

/-- Art. 2:392 lid 1 en 5, 2:396 lid 7 en 2:403 lid 3: de overige gegevens zijn compleet. `doenZichVoor`: de gegevens waarvoor aanleiding is, zoals
een nevenvestiging (f) of een statutaire bijdrage in een tekort die "van de wettelijke bepalingen afwijkt" (c). De accountantsverklaring, "of een
mededeling waarom deze ontbreekt" (a), hoort er altijd bij. -/
@[artikel "2:392" 1, artikel "2:392" 5, artikel "2:396" 7, artikel "2:403" 3]
def overigeGegevensCompleet (r : Rechtsvorm) (g : Grootte) (groepsvrijstelling : Bool) (doenZichVoor bijgevoegd : List OverigGegeven) : Bool :=
  !art2_403_lid3_geldt groepsvrijstelling 392 || (.accountantsverklaring :: doenZichVoor).all fun o => !o.verplicht r g || bijgevoegd.contains o

/-- **Wie geen nevenvestiging heeft, hoeft er niets over te melden; wie er een verzwijgt, is niet compleet.** Met de groepsvrijstelling vervallen
bestuursverslag en overige gegevens, maar de regels over de inrichting (art. 2:361) en de groottetoets (art. 2:396) niet. -/
theorem overigeGegevens_voordoen (r : Rechtsvorm) (g : Grootte) (z b : List OverigGegeven) :
    overigeGegevensCompleet r .groot false [] [.accountantsverklaring] = true ∧ overigeGegevensCompleet r .groot false [] [] = false ∧
    overigeGegevensCompleet r .middelgroot false [.nevenvestigingen] [.accountantsverklaring] = false ∧
    overigeGegevensCompleet r .middelgroot false [.nevenvestigingen] [.accountantsverklaring, .nevenvestigingen] = true ∧
    overigeGegevensCompleet .stichting .groot false [.winstbestemming] [.accountantsverklaring] = true ∧
    overigeGegevensCompleet .cooperatie .groot false [.winstbestemming] [.accountantsverklaring] = false ∧
    overigeGegevensCompleet r g true z b = true ∧ overigeGegevensCompleet r .klein false z b = true ∧
    bestuursverslagNodig .middelgroot false = true ∧ bestuursverslagNodig .klein false = false ∧ bestuursverslagNodig g true = false ∧
    [390, 391, 394, 395].map (art2_403_lid3_geldt true) = [true, false, false, true] ∧ art2_403_lid3_geldt false 392 = true := by
  refine ⟨by cases r <;> decide, by cases r <;> decide, by cases r <;> decide, by cases r <;> decide, by decide, by decide, rfl, ?_, by decide,
    by decide, by cases g <;> decide, by decide, by decide⟩
  simp [overigeGegevensCompleet, OverigGegeven.verplicht]

/-- Art. 2:405 lid 1: een geconsolideerde jaarrekening toont de cijfers van alle maatschappijen van de groep of het groepsdeel "als één geheel". `groep` en `opgenomen`
zijn nummers; er mogen ook andere maatschappijen in staan. -/
@[artikel "2:405" 1]
def art2_405_geconsolideerd (alsEenGeheel : Bool) (groep opgenomen : List Nat) : Bool := alsEenGeheel && groep.all opgenomen.contains

/-- **Een dochter weglaten kan niet, een extra maatschappij opnemen wel.** Ook losse jaarrekeningen naast elkaar zijn geen consolidatie. -/
theorem art2_405_volledig (g o : List Nat) (n : Nat) (hn : n ∈ g) (ho : o.contains n = false) : art2_405_geconsolideerd true g o = false ∧
    art2_405_geconsolideerd true [1, 2] [1, 2, 3] = true ∧ art2_405_geconsolideerd false g o = false := by
  refine ⟨?_, by decide, rfl⟩
  simp only [art2_405_geconsolideerd, Bool.true_and]
  exact List.all_eq_false.2 ⟨n, hn, by simpa using ho⟩

/-! ## De accountant (art. 2:393) -/

/-- Wie een jaarrekening zou kunnen controleren. -/
@[artikel "2:393" 1]
inductive Controleur where
  | registeraccountant
  /-- Een Accountant-Administratieconsulent. `aantekening`: die van art. 36 lid 2 onder i van de Wet op het accountantsberoep. -/
  | accountantAdministratieconsulent (aantekening : Bool)
  /-- Een wettelijke auditor (art. 27 lid 1 Wet toezicht accountantsorganisaties). -/
  | wettelijkeAuditor
  /-- Een organisatie. `vanBevoegden`: daarin werken accountants samen die zelf mogen worden aangewezen. -/
  | organisatie (vanBevoegden : Bool)
  /-- Bijvoorbeeld een boekhouder of belastingadviseur. -/
  | ander
  deriving DecidableEq, Repr

/-- **Koppelpunt Awb 4:64, 4:78, Gemeentewet 213, Provinciewet 217, Waterschapswet 109 en Wet RO 104.** Art. 2:393 lid 1: hij mag de jaarrekening onderzoeken. -/
@[artikel "2:393" 1]
def Controleur.bevoegd : Controleur → Bool
  | .registeraccountant | .wettelijkeAuditor => true
  | .accountantAdministratieconsulent a => a
  | .organisatie b => b
  | .ander => false

/-- Art. 2:393 lid 1 met 2:396 lid 7: de rechtspersoon moet de jaarrekening laten controleren. -/
@[artikel "2:393" 1, artikel "2:396" 7]
def art2_393_controleplicht (f : Ondernemingsfeiten) (r : Rechtsvorm) (g : Grootte) : Bool := art2_360_titel9 f r && g != .klein

/-- **Een kleine bv hoeft geen accountant en geen overige gegevens, een middelgrote allebei.** -/
theorem art2_396_lid7_klein (f : Ondernemingsfeiten) (r : Rechtsvorm) (o : OverigGegeven) : art2_393_controleplicht f r .klein = false ∧
    o.verplicht r .klein = false ∧ art2_393_controleplicht f .beslotenVennootschap .middelgroot = true ∧
    OverigGegeven.verplicht .beslotenVennootschap .middelgroot o = true := by
  cases r <;> cases o <;> simp [art2_393_controleplicht, art2_360_titel9, OverigGegeven.verplicht]

/-- Wat een accountantsverklaring ten minste bevat (art. 2:393 lid 5). -/
@[artikel "2:393" 5]
inductive Verklaringsonderdeel where
  /-- a -/ | jaarrekeningEnVoorschriften
  /-- b -/ | reikwijdteEnRichtlijnen
  /-- c -/ | oordeelInzichtEnRegels
  /-- d -/ | bijzondereAandacht
  /-- e -/ | tekortkomingenVerslag
  /-- f -/ | verslagVerenigbaar
  /-- g -/ | materieleOnjuistheden
  /-- h: "gerede twijfel" of de rechtspersoon zijn werkzaamheden kan voortzetten. -/
  | onzekerheidVoortbestaan
  /-- i -/ | vestigingsplaats
  deriving DecidableEq, Repr

/-- Alle onderdelen van art. 2:393 lid 5. -/
@[artikel "2:393" 5]
def Verklaringsonderdeel.alle : List Verklaringsonderdeel :=
  [.jaarrekeningEnVoorschriften, .reikwijdteEnRichtlijnen, .oordeelInzichtEnRegels, .bijzondereAandacht, .tekortkomingenVerslag, .verslagVerenigbaar,
   .materieleOnjuistheden, .onzekerheidVoortbestaan, .vestigingsplaats]

/-- De vier vormen van de verklaring (art. 2:393 lid 6). -/
@[artikel "2:393" 6]
inductive Accountantsoordeel where
  | goedkeurend | metBeperking | afkeurend | oordeelonthouding
  deriving DecidableEq, Repr

/-- Een accountantsverklaring bij de jaarrekening. -/
@[artikel "2:393" 5, artikel "2:393" 6]
structure Controleverklaring where
  door : Controleur
  onderdelen : List Verklaringsonderdeel
  oordeel : Accountantsoordeel
  ondertekendEnGedagtekend : Bool
  /-- Onderdeel h meldt een onzekerheid over het voortbestaan. -/
  onzekerVoortbestaan : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:393 lid 1, 5 en 6: de verklaring voldoet, ook als het oordeel afkeurend is. -/
@[artikel "2:393" 1, artikel "2:393" 5, artikel "2:393" 6]
def Controleverklaring.volledig (v : Controleverklaring) : Bool := v.door.bevoegd && Verklaringsonderdeel.alle.all v.onderdelen.contains && v.ondertekendEnGedagtekend

/-- Art. 2:393 lid 7: de jaarrekening kan worden vastgesteld: het orgaan kon de verklaring lezen, of de overige gegevens noemen een wettige grond voor haar
ontbreken. -/
@[artikel "2:393" 7]
def art2_393_lid7_vaststellen (verklaring : Option Controleverklaring) (wettigeGrondGemeld : Bool) : Bool := verklaring.any (·.volledig) || wettigeGrondGemeld

/-- **Een afgekeurde jaarrekening kan worden vastgesteld, een niet gecontroleerde niet.** De vergadering moet het oordeel kennen, niet krijgen wat zij hoopt. -/
theorem art2_393_lid7_afgekeurd (o : Accountantsoordeel) : art2_393_lid7_vaststellen (some ⟨.registeraccountant, Verklaringsonderdeel.alle, o, true, false⟩) false = true ∧
    art2_393_lid7_vaststellen none false = false ∧ art2_393_lid7_vaststellen (some ⟨.ander, Verklaringsonderdeel.alle, o, true, false⟩) false = false := by
  cases o <;> decide

/-- Geen enkel onderdeel mag ontbreken. -/
theorem art2_393_lid5_alles (v : Controleverklaring) (o : Verklaringsonderdeel) (h : v.onderdelen.contains o = false) : v.volledig = false := by
  have : Verklaringsonderdeel.alle.all v.onderdelen.contains = false := List.all_eq_false.2 ⟨o, by cases o <;> decide, by rw [h]; decide⟩
  simp [Controleverklaring.volledig, this]

/-- **Blijkt de fout pas later, dan hoort het handelsregister het ook**, behalve als een beursfonds haar al aan de AFM meldde. De aandeelhouders horen het altijd. -/
theorem art2_362_lid6_melden (o a : Bool) : (art2_362_lid6_plichten true o a).contains .berichtLedenOfAandeelhouders = true ∧
    (art2_362_lid6_plichten true o a).contains .mededelingHandelsregister = !a ∧ (art2_362_lid6_plichten true o a).contains .accountantsverklaring = o ∧
    art2_362_lid6_plichten false o a = [] := by cases o <;> cases a <;> decide

end Wetgeving.BurgerlijkWetboek
