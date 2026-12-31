import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtshandelingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.Eigendom
import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.Oeverlijn
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.HuurEnPacht

/-!
# Burgerlijk Wetboek Boek 7, titel 5: pacht, algemene bepalingen (art. 7:313–7:317)

Bron: BWBR0005290, toestand 9 december 2026 (`BWBR0005290_2026-12-09_0.xml`).
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Boek 5 wordt gelezen uit de Lean-bestanden die er al zijn: art. 5:17 in `Boek5/Eigendom.lean`, art. 5:29–5:34 in `Boek5/Oeverlijn.lean`.
Art. 7:311 en 7:312 (wat pacht is, en de landbouw) staan in `HuurEnPacht.lean` en worden hier gebruikt.

Dit bestand bevat: wat verpacht wordt (7:313), het pleegkind in deze titel (7:314), de oever (7:315), de vruchten (7:316) en de vorm (7:317).

**Lezingen.** Hier staat elke keuze die de tekst open laat, met de andere lezing erbij.
- *7:313 lid 2:* "geldt mede" betekent dat de regels voor los land ook gelden voor gebouwen die voor de landbouw dienen, ook als er geen land bij hoort. De andere lezing: alleen als het gebouw bij een hoeve hoort. Wij volgen de eerste.
- *7:313 lid 3:* de tekst noemt "een of meer gebouwen ... verpacht". Elke overeenkomst is pacht volgens 7:311, dus ter uitoefening van de landbouw. Daarom eisen wij `landbouw` voor beide overeenkomsten, net als in lid 1 en 2. Gekozen-niet: gebouwen zonder landbouw meetellen. Tegenvoorbeeld: een los stuk land voor de landbouw en een opslagloods van dezelfde partijen, verhuurd als opslag. Dat is geen pacht (7:311), dus geen hoeve, en lid 3 geldt niet. Een overeenkomst met gebouwen telt wel mee als er grond bij zit.
- *7:315, 5:30 lid 1 en 2:* de vastlegging "geldt jegens een ieder". Zij bindt dus ook een verpachter die er zelf niet bij was, zoals wie het land later kocht of wie geen eigenaar is. Wie erbij was, telt alleen voor de vraag of er een vastlegging is: de werkelijke eigenaar van toen, of de ingeschrevene in zijn plaats zonder tijdig verzet (`art5_30_geldtVoorEigenaar`). Andere lezing: "de verpachter ... is gebonden" vraagt dat de verpachter zelf partij was.
- *7:315, 5:34:* 7:315 noemt 5:29 en 5:34 samen. De omvang gebruikt 5:29, de grens die meeschuift. 5:34, waar de oeverlijn ligt, zit in `art7_315_landzijde`. De twee zijn niet in één functie gecombineerd.
- *7:316 lid 2:* de uitzondering geldt alleen voor ontbinding door de rechter die anders bepaalt. Buitengerechtelijke ontbinding noemt de tekst niet. De andere lezing: elke ontbinding.
- *7:317 lid 2:* "de overeenkomst" is de pachtovereenkomst (aangaan). Voor wijziging en beëindiging geeft lid 2 geen vordering. De andere lezing: ook voor die twee.
- *7:317 lid 3:* alleen een nietig beding wordt door de rechter in overeenstemming met de wet gebracht. Een vernietigbaar beding blijft staan tot het is vernietigd.
- *7:317 lid 1:* de tekst zegt niet welk gevolg een mondelinge handeling heeft (nietig of alleen niet af te dwingen). Wij modelleren alleen de vorm. Lid 2 geeft één gevolg, de vordering.

**Invoer.** Open normen zijn invoer en geen oordeel: "meest gerede partij", "zoveel mogelijk naar de bedoelingen", "duurzaam", "onderhouden", "opgevoed", "dezelfde partijen", en of goederen voor de landbouw dienen.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wat verpacht wordt: hoeve en los land (art. 7:313) -/

/-- De feiten over wat er verpacht wordt: gebouwen en grond. `landbouw`: het dient tot de uitoefening van de landbouw (art. 7:312). -/
structure Pachtgoed where
  /-- Een of meer gebouwen of gedeelten daarvan (art. 7:313 lid 1 en 2). -/
  gebouwen : Bool := false
  /-- Het daarbij behorende land, dienende tot de uitoefening van de landbouw (art. 7:313 lid 1). -/
  land : Bool := false
  landbouw : Bool := false
  /-- Daarbij behorende grond die niet tot de landbouw dient, met de houtopstanden erop (art. 7:313 lid 4). Bosbouw valt buiten de landbouw (art. 7:312). De houtopstanden zelf maken voor de regel geen verschil; de regel kijkt naar de grond. -/
  nietLandbouwgrond : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:313 lid 4: de daarbij behorende gronden die niet tot de landbouw dienen, met de houtopstanden erop, horen bij hoeve en los land. Die grond is "daarbij behorend" aan een hoofdland (`land`, dienend tot de landbouw); zonder hoofdland is er niets waar zij bij hoort. -/
@[artikel "7:313" 4]
def art7_313_lid4_begrepen (p : Pachtgoed) : Bool := p.land && p.landbouw && p.nietLandbouwgrond

/-- Los land, zoals lid 3 het gebruikt: een hoofdland dienend tot de landbouw, zonder gebouwen. De tekst definieert het niet; zie lid 4 voor de daarbij behorende gronden. -/
def Pachtgoed.losLand (p : Pachtgoed) : Bool := p.land && p.landbouw && !p.gebouwen

/-- Art. 7:313 lid 1: een hoeve is een complex van een of meer gebouwen of gedeelten daarvan en het daarbij behorende land, dienende tot de uitoefening van de landbouw. -/
@[artikel "7:313" 1]
def art7_313_lid1_hoeve (p : Pachtgoed) : Bool := p.gebouwen && p.land && p.landbouw

/-- Art. 7:313 lid 2: wat de titel voor los land bepaalt, geldt mede voor gebouwen of gedeelten daarvan die dienen tot de uitoefening van de landbouw. -/
@[artikel "7:313" 2]
def art7_313_lid2_gebouwGeldtAlsLosLand (p : Pachtgoed) : Bool := p.gebouwen && p.landbouw

/-- Art. 7:313 lid 3: twee overeenkomsten tussen dezelfde partijen, één voor los land en één voor gebouwen of gedeelten daarvan, gelden voor de hoeve-regels samen vanaf de dag waarop de laatste is gesloten. Beide zijn pacht ter uitoefening van de landbouw (art. 7:311), dus beide met `landbouw`. `none`: de tekst is niet van toepassing. -/
@[artikel "7:313" 3]
def art7_313_lid3_hoeveVanaf (zelfdePartijen : Bool) (a b : Pachtgoed) (gesloten gesloten' : Dag) : Option Dag :=
  if zelfdePartijen && a.landbouw && b.landbouw && ((a.losLand && b.gebouwen) || (a.gebouwen && b.losLand)) then some (max gesloten gesloten') else none

/-- **Een hoeve heeft grond en gebouwen. Een schuur zonder grond is geen hoeve, maar de regels voor los land gelden wel voor haar. Een weiland is los land.** -/
theorem art7_313_hoeveOfLosLand :
    art7_313_lid1_hoeve { gebouwen := true, land := true, landbouw := true } = true ∧
    art7_313_lid1_hoeve { gebouwen := true, landbouw := true } = false ∧
    art7_313_lid1_hoeve { land := true, landbouw := true } = false ∧
    art7_313_lid2_gebouwGeldtAlsLosLand { gebouwen := true, landbouw := true } = true ∧
    art7_313_lid2_gebouwGeldtAlsLosLand { gebouwen := true, land := true, landbouw := true } = true ∧
    art7_313_lid2_gebouwGeldtAlsLosLand { land := true, landbouw := true } = false ∧
    ({ land := true, landbouw := true } : Pachtgoed).losLand = true := by decide

/-- **Pacht je eerst het land en later de schuur bij dezelfde verpachter, dan gelden de hoeve-regels voor beide vanaf de laatste sluiting.** Bij andere partijen, bij twee keer alleen land, of als een van beide niet voor de landbouw is, gebeurt dat niet. Een hoeve als tweede overeenkomst telt ook: zij bevat gebouwen. -/
theorem art7_313_lid3_laatsteSluiting :
    let los : Pachtgoed := { land := true, landbouw := true }
    let schuur : Pachtgoed := { gebouwen := true, landbouw := true }
    let d1 := Datum.nr ⟨2020, 1, 1⟩
    let d2 := Datum.nr ⟨2024, 5, 1⟩
    art7_313_lid3_hoeveVanaf true los schuur d1 d2 = some d2 ∧
    art7_313_lid3_hoeveVanaf true schuur los d2 d1 = some d2 ∧
    art7_313_lid3_hoeveVanaf false los schuur d1 d2 = none ∧
    art7_313_lid3_hoeveVanaf true los los d1 d2 = none ∧
    art7_313_lid3_hoeveVanaf true los { gebouwen := true, land := true, landbouw := true } d1 d2 = some d2 ∧
    art7_313_lid3_hoeveVanaf true los { gebouwen := true, landbouw := true } d2 d1 = some d2 ∧
    art7_313_lid3_hoeveVanaf true los { gebouwen := true } d1 d2 = none ∧
    art7_313_lid3_hoeveVanaf true { land := true } schuur d1 d2 = none := by
  decide +kernel

/-- **Een schuur die vast aan de grond zit, is pacht als zij voor de landbouw is verpacht. Een kar die er los op staat, is dat niet.** De regels voor los land gelden voor de schuur (art. 7:313 lid 2), en pacht is een onroerende zaak (art. 7:311 en 3:3). -/
theorem art7_313_lid2_schuurIsPacht :
    let schuur : Object := { gebouwOfWerk := true, duurzaamRechtstreeksVerenigd := true }
    let kar : Object := { gebouwOfWerk := true }
    art7_313_lid2_gebouwGeldtAlsLosLand { gebouwen := true, landbouw := true } = true ∧
    art7_311_pacht { object := schuur, verbintenisTotGebruik := true, tegenprestatie := true, voorBedrijfsmatigeLandbouw := true } = true ∧
    art7_311_pacht { object := kar, verbintenisTotGebruik := true, tegenprestatie := true, voorBedrijfsmatigeLandbouw := true } = false := by
  decide

/-- **Een bos hoort bij de hoeve of het los land als er een hoofdland is, ook al is bosbouw geen landbouw.** Gewone landbouwgrond valt niet onder lid 4, en een hoeve zonder daarbij behorende grond evenmin. Art. 7:312 sluit de bosbouw uit van de landbouw; lid 4 noemt de houtopstanden bij de grond, en de regel kijkt naar de grond. Bij een hoeve met gebouwen is het geen los land, en een bos zonder hoofdland is geen los land. -/
theorem art7_313_lid4_bos :
    art7_313_lid4_begrepen { gebouwen := true, land := true, landbouw := true, nietLandbouwgrond := true } = true ∧
    art7_312_landbouw .bosbouw true = false ∧
    ({ gebouwen := true, land := true, landbouw := true, nietLandbouwgrond := true } : Pachtgoed).losLand = false ∧
    art7_313_lid4_begrepen { land := true, landbouw := true, nietLandbouwgrond := true } = true ∧
    ({ land := true, landbouw := true, nietLandbouwgrond := true } : Pachtgoed).losLand = true ∧
    art7_313_lid4_begrepen { land := true, landbouw := true } = false ∧
    art7_313_lid4_begrepen { gebouwen := true, land := true, landbouw := true } = false ∧
    art7_313_lid4_begrepen { nietLandbouwgrond := true } = false ∧
    art7_313_lid4_begrepen { landbouw := true, nietLandbouwgrond := true } = false ∧
    art7_313_lid4_begrepen { land := true, nietLandbouwgrond := true } = false ∧
    ({ nietLandbouwgrond := true } : Pachtgoed).losLand = false := by
  decide

/-! ## Pleegkind in deze titel (art. 7:314) -/

/-- Art. 7:314: in deze titel is een pleegkind wie duurzaam als eigen kind is onderhouden en opgevoed. De omschrijving geldt alleen voor deze titel; art. 1:241 lid 3 heeft een eigen begrip (`Boek1/Minderjarigen.lean`). -/
@[artikel "7:314"]
def art7_314_pleegkind (duurzaam onderhouden opgevoed : Bool) : Bool := duurzaam && onderhouden && opgevoed

/-- **Een pleegkind moet duurzaam zijn, en als eigen kind zowel onderhouden als opgevoed. Eén van de drie is niet genoeg.** -/
theorem art7_314_alleDrie :
    art7_314_pleegkind true true true = true ∧ art7_314_pleegkind true true false = false ∧
    art7_314_pleegkind true false true = false ∧ art7_314_pleegkind false true true = false := by
  decide

/-! ## Langs het water (art. 7:315) -/

/-- Art. 7:315 met 5:29, 5:30 lid 1 en lid 2: schuift de omvang van het gepachte langs een water op dag `op` mee met de oeverlijn? Ja, tenzij de verpachter gebonden is aan de vastlegging `v` (5:30–5:32). Een vastlegging geldt "jegens een ieder" (5:30 lid 1), dus ook voor een verpachter die er niet bij was. Zij geldt als de eigenaar van toen partij was (`eigenaarWasPartij`), of de ingeschrevene in zijn plaats zonder tijdig verzet (5:30 lid 2). Daarna geldt `grensVerplaatst` uit Boek 5, dat de datum controleert. 7:315 noemt 5:29 en 5:34 samen; deze functie gebruikt 5:29, en 5:34 zit in `art7_315_landzijde`. -/
@[artikel "7:315"]
def art7_315_omvangVolgtOever (v : Option Grensvastlegging) (eigenaarWasPartij schijneigenaarWasPartij verzetVoorInschrijving : Bool)
    (o : Oeververschuiving) (op : Dag) : Bool :=
  grensVerplaatst (if art5_30_geldtVoorEigenaar eigenaarWasPartij schijneigenaarWasPartij verzetVoorInschrijving then v else none) o op

/-- Art. 7:315 met 5:34: ligt grond langs het water op deze hoogte aan de landzijde van de oeverlijn, en dus bij het gepachte? Dat is `Waterstand.landzijde`. -/
@[artikel "7:315"]
def art7_315_landzijde (w : Waterstand) (hoogte : Int) (landplanten : Bool) : Bool :=
  w.landzijde hoogte landplanten

/-- **Een weiland aan het water groeit mee met de oever, tot de eigenaars van land en water de grens hebben vastgelegd; wie daarna verpachter wordt, zit daaraan vast. Was de ingeschrevene partij, dan bindt de vastlegging ook de werkelijke eigenaar, tenzij die vóór de inschrijving verzette.** Een droogmaking neemt de grens niet mee. Grond boven de normale waterstand ligt aan de landzijde; grond eronder alleen als er planten op groeien die niet in het water leven. -/
theorem art7_315_pachtVolgtOever :
    let akte := Grensvastlegging.akte (Datum.nr ⟨2026, 3, 2⟩) (Datum.nr ⟨2026, 3, 11⟩)
    let na := Datum.nr ⟨2026, 4, 1⟩
    let peil : Waterstand := ⟨0, none⟩
    art7_315_omvangVolgtOever none false false false .natuurlijk na = true ∧
    art7_315_omvangVolgtOever (some akte) true false false .natuurlijk na = false ∧
    art7_315_omvangVolgtOever (some akte) false true false .natuurlijk na = false ∧
    art7_315_omvangVolgtOever (some akte) false true true .natuurlijk na = true ∧
    art7_315_omvangVolgtOever (some akte) false false false .natuurlijk na = true ∧
    art7_315_omvangVolgtOever none true false false .opzettelijkeDrooglegging na = false ∧
    art7_315_landzijde peil 50 false = true ∧
    art7_315_landzijde peil (-10) false = false ∧
    art7_315_landzijde peil (-10) true = true := by
  decide +kernel

/-! ## De vruchten (art. 7:316) -/

/-- Art. 7:316 lid 1 met 5:17: het recht van de pachter op de vruchten is een genotsrecht. Een afgescheiden vrucht is van de pachter. Zolang zij aan de plant hangt, is zij bestanddeel (`none`). -/
@[artikel "7:316" 1]
def art7_316_lid1_vrucht (verpachter pachter : String) (afgescheiden : Bool) : Option String :=
  vruchtVan verpachter (some pachter) afgescheiden

/-- **Wat de pachter van het land plukt, is van de pachter. Wat nog aan de plant zit, is bestanddeel van het land.** -/
theorem art7_316_lid1_plukken :
    art7_316_lid1_vrucht "verpachter" "pachter" true = some "pachter" ∧
    art7_316_lid1_vrucht "verpachter" "pachter" false = none := by
  decide

/-- Hoe de pacht eindigde, voor de vraag wie de vruchten krijgt die dan nog te velde staan (art. 7:316 lid 2). `anders`: de rechter heeft bij de ontbinding anders bepaald. -/
@[artikel "7:316" 2]
inductive Pachteinde where
  /-- De pacht liep af. -/
  | verstreken
  /-- De pacht is opgezegd. -/
  | opgezegd
  /-- De rechter heeft de overeenkomst ontbonden; `anders` is waar als hij bepaalde dat de vruchten anders toekomen. -/
  | ontbondenDoorRechter (anders : Bool)
  /-- Ontbonden buiten de rechter om; de tekst noemt dat niet. -/
  | ontbondenBuitengerechtelijk
  deriving DecidableEq, Repr

/-- Art. 7:316 lid 2: komen de vruchten die bij het einde van de pacht nog te velde staan, toe aan de pachter? Ja, tenzij de rechter bij ontbinding anders heeft bepaald. -/
@[artikel "7:316" 2]
def Pachteinde.teVeldeVanPachter : Pachteinde → Bool
  | .verstreken | .opgezegd | .ontbondenBuitengerechtelijk => true
  | .ontbondenDoorRechter anders => !anders

/-- **De pachter krijgt wat nog op het land staat, ook als de pacht eindigt. Alleen een rechter die bij de ontbinding anders bepaalt, neemt het hem af.** -/
theorem art7_316_lid2_teVelde :
    Pachteinde.verstreken.teVeldeVanPachter = true ∧ Pachteinde.opgezegd.teVeldeVanPachter = true ∧
    (Pachteinde.ontbondenDoorRechter false).teVeldeVanPachter = true ∧
    (Pachteinde.ontbondenDoorRechter true).teVeldeVanPachter = false ∧
    Pachteinde.ontbondenBuitengerechtelijk.teVeldeVanPachter = true := by
  decide

/-! ## De vorm (art. 7:317) -/

/-- De handelingen die schriftelijk moeten (art. 7:317 lid 1). -/
@[artikel "7:317" 1]
inductive Pachthandeling where
  /-- De pachtovereenkomst. -/
  | aangaan
  /-- De overeenkomst tot wijziging van een pachtovereenkomst. -/
  | wijziging
  /-- De overeenkomst tot beëindiging van een pachtovereenkomst. -/
  | beeindiging
  deriving DecidableEq, Repr

/-- Art. 7:317 lid 1: is de handeling vastgelegd? Alleen als zij schriftelijk is, voor alle drie de handelingen. -/
@[artikel "7:317" 1]
def art7_317_lid1_vormVoldaan (h : Pachthandeling) (schriftelijk : Bool) : Bool :=
  match h with
  | .aangaan | .wijziging | .beeindiging => schriftelijk

/-- **Voor alle drie de handelingen telt een mondelinge afspraak niet als vorm, en een schriftelijke wel.** -/
theorem art7_317_lid1_schriftelijk (h : Pachthandeling) :
    art7_317_lid1_vormVoldaan h false = false ∧ art7_317_lid1_vormVoldaan h true = true := by
  cases h <;> exact ⟨rfl, rfl⟩

/-- Art. 7:317 lid 2: zolang de pachtovereenkomst niet schriftelijk is aangegaan, kan de meest gerede partij de schriftelijke vastlegging vorderen. `meestGerede` is invoer: wie dat is, is een oordeel. -/
@[artikel "7:317" 2]
def art7_317_lid2_vorderbaar (schriftelijkAangegaan meestGerede : Bool) : Bool :=
  !schriftelijkAangegaan && meestGerede

/-- **De vordering om het op schrift te zetten bestaat zolang het er niet staat, en alleen voor de meest gerede partij.** -/
theorem art7_317_lid2_ophoudt :
    art7_317_lid2_vorderbaar true true = false ∧
    art7_317_lid2_vorderbaar true false = false ∧
    art7_317_lid2_vorderbaar false false = false ∧
    art7_317_lid2_vorderbaar false true = true := by
  decide

/-- Wat de rechter met een beding doet als hij de overeenkomst vastlegt (art. 7:317 lid 3). -/
inductive Vastgelegd where
  /-- Het beding was niet nietig en blijft zoals bedongen. -/
  | zoalsBedongen
  /-- Het beding was nietig en is in overeenstemming met de wet gebracht. `naarBedoeling`: zo veel mogelijk naar de bedoelingen van partijen. Dat oordeel is van de rechter: invoer. -/
  | inWetGebracht (naarBedoeling : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:317 lid 3: legt de rechter de overeenkomst vast "in het in het vorige lid bedoelde geval" (`gevorderd`: de vordering van lid 2 slaagt), dan worden nietige bedingen zo veel mogelijk naar de bedoelingen van partijen in overeenstemming met de wet gebracht. Of een beding nietig is, volgt uit `Geldigheid` (Boek 3). -/
@[artikel "7:317" 3]
def art7_317_lid3_vastlegging (gevorderd : Bool) (g : Geldigheid) (naarBedoeling : Bool) : Option Vastgelegd :=
  if gevorderd then
    match g with
    | .nietig => some (.inWetGebracht naarBedoeling)
    | .geldig | .vernietigbaar => some .zoalsBedongen
  else none

/-- **Een nietig beding legt de rechter niet vast zoals bedongen: hij brengt het in overeenstemming met de wet. Een vernietigbaar beding blijft staan tot het is vernietigd. Staat de overeenkomst al op schrift, dan legt hij niets vast.** -/
theorem art7_317_lid3_nietigNiet (b : Bool) :
    art7_317_lid3_vastlegging (art7_317_lid2_vorderbaar false true) .nietig b = some (.inWetGebracht b) ∧
    art7_317_lid3_vastlegging (art7_317_lid2_vorderbaar false true) .vernietigbaar b = some .zoalsBedongen ∧
    art7_317_lid3_vastlegging (art7_317_lid2_vorderbaar false true) .geldig b = some .zoalsBedongen ∧
    art7_317_lid3_vastlegging (art7_317_lid2_vorderbaar true true) .nietig b = none :=
  ⟨rfl, rfl, rfl, rfl⟩

end Wetgeving.BurgerlijkWetboek
