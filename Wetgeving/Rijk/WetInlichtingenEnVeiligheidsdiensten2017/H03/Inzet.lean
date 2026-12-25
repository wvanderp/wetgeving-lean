import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H03.Toestemming

/-!
# Wiv 2017: observeren, agenten, doorzoeken, DNA, brieven en binnendringen (art. 38–45)

Bron: zie `H01/Begrippen.lean`. Wie toestemming geeft en hoe lang staat in `Bevoegdheden.lean`, de bewaartermijnen in
`Bewaren.lean`.
-/

namespace Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017

/-! ## Wat het verzoek extra moet bevatten -/

/-- De gegevens die een verzoek naast art. 29 lid 2 moet bevatten, met de plaats in de wet. -/
@[artikel "40" 4, artikel "42" 5, artikel "43" 3, artikel "43" 4, artikel "43" 6, artikel "44" 2, artikel "45" 4, artikel
  "45" 11, artikel "47" 3, artikel "48" 3,
  artikel "50" 2, artikel "50" 4, artikel "53" 3, artikel "54" 3, artikel "57" 3]
def Bevoegdheid.extraInVerzoek : Bevoegdheid → List String
  | .observerenInWoning => ["adres van de woning", "soort middel"]
  | .doorzoekenWoning => ["adres van de woning"]
  | .dnaOnderzoek => ["persoon, voor zover bekend", "celmateriaal of voorwerp en hoe het is verkregen"]
  | .dnaLangerWachten => ["waarom het onderzoek niet binnen drie maanden kon"]
  | .dnaVerdereVerwerking => ["beoogde verdere verwerking", "derde aan wie wordt verstrekt, voor zover van toepassing"]
  | .brievenOpenen => ["naam en adres van de instelling van post of vervoer"]
  | .binnendringen | .binnendringenViaDerde =>
    ["technische risico's", "bevoegdheden van art. 45 lid 2, voor zover van toepassing", "aanduiding van het werk, zo mogelijk"]
  | .ontsleutelopdrachtWerk => ["identiteit van de persoon", "omschrijving van het geautomatiseerde werk"]
  | .tap => ["nummer of technisch kenmerk, voor zover van toepassing", "identiteit van persoon of organisatie"]
  | .bulkinterceptie => ["waarom ook de inhoud nodig is, voor zover van toepassing", "typering van de telecommunicatie"]
  | .bulkSelecteren => ["identiteit of omschrijving van het onderwerp"]
  | .bulkDataAnalyse => ["vorm van data-analyse", "gegevensbestanden, voor zover van toepassing"]
  | .medewerkingTap | .medewerkingBulk => ["identiteit van de aanbieder", "soort medewerking"]
  | .opgeslagenGegevens => ["nummer of andere aanduiding van de gebruiker", "omschrijving van de gegevens", "periode"]
  | .ontsleutelopdrachtCommunicatie => ["identiteit van de persoon", "omschrijving van de communicatie"]
  | _ => []

/-- **Elk verzoek dat de toetsingscommissie krijgt, vraagt meer dan art. 29, behalve dat voor het verkennen van bulk** (art.
49). Juist voor die stap vraagt de wet geen nadere omschrijving. -/
theorem extraInVerzoek_getoetst (b : Bevoegdheid) (h : b.getoetst = true) :
    b.extraInVerzoek = [] ↔ b = .bulkVerkennen ∨ b = .bulkSelectieonderzoek := by
  cases b <;> simp [Bevoegdheid.extraInVerzoek] <;> (revert h; decide)

/-! ## Art. 39: informanten -/

/-- Art. 39 lid 1 en 2: een verzoek om gegevens aan wie dan ook. De ambtenaar legitimeert zich bij een verantwoordelijke voor
een gegevensverwerking. -/
@[artikel "39" 1, artikel "39" 2]
def art39_verzoekInOrde (kanGegevensVerstrekken aanVerantwoordelijke gelegitimeerd : Bool) : Bool :=
  kanGegevensVerstrekken && (!aanVerantwoordelijke || gelegitimeerd)

/-- Een bezoek aan een beheerder van een gegevensbestand zonder legitimatie is geen geldig verzoek; aan ieder ander hoeft de
ambtenaar zich niet bekend te maken. -/
theorem art39_legitimatie : art39_verzoekInOrde true true false = false ∧ art39_verzoekInOrde true false false = true := by decide

/-- Bepalingen van deze wet op grond waarvan iemand gegevens aan een dienst geeft. -/
@[artikel "39" 5, artikel "41" 1, artikel "52" 4, artikel "54" 5, artikel "55" 5, artikel "56" 5]
inductive Verstrekkingsgrond where
  | informant                    -- art. 39 lid 1
  | agent                        -- art. 41 lid 1, tweede zin
  | technischeGegevensAanbieder  -- art. 52
  | medewerkingAanbieder         -- art. 53
  | opgeslagenGegevens           -- art. 54
  | verkeersgegevens             -- art. 55
  | gebruikersgegevens           -- art. 56
  | ontsleutelen                 -- art. 45 lid 9 en 57
  deriving DecidableEq, Repr

/-- Art. 39 lid 5, 41 lid 1, 52 lid 4, 54 lid 5, 55 lid 5 en 56 lid 5: wettelijke voorschriften die verstrekking beperken,
gelden niet. -/
@[artikel "39" 5, artikel "41" 1, artikel "52" 4, artikel "54" 5, artikel "55" 5, artikel "56" 5]
def Verstrekkingsgrond.anderVoorschriftWijkt : Verstrekkingsgrond → Bool
  | .medewerkingAanbieder | .ontsleutelen => false
  | _ => true

/-- Is degene die wordt benaderd verplicht te voldoen? -/
@[artikel "39" 1, artikel "45" 12, artikel "52" 3, artikel "53" 5, artikel "54" 4, artikel "55" 4, artikel "56" 3, artikel "57" 4]
def Verstrekkingsgrond.verplicht : Verstrekkingsgrond → Bool
  | .informant | .agent => false
  | _ => true

/-- **Een informant mag, maar hoeft niet.** Art. 39 haalt zijn geheimhoudingsplicht weg zonder hem te verplichten. Bij
ontsleutelen is het omgekeerd: de opdracht verplicht, maar de wet zegt niet dat andere voorschriften wijken. -/
theorem art39_vrijwillig :
    (Verstrekkingsgrond.informant.anderVoorschriftWijkt = true ∧ Verstrekkingsgrond.informant.verplicht = false) ∧
      (Verstrekkingsgrond.ontsleutelen.anderVoorschriftWijkt = false ∧ Verstrekkingsgrond.ontsleutelen.verplicht = true) := by
        decide

/-- Art. 39 lid 3 en 4: hoe een informant kan voldoen. Bij rechtstreekse toegang mag de dienst haar eigen gegevens
vergelijken; daarvoor gelden bij amvb gestelde maatregelen. -/
@[artikel "39" 3, artikel "39" 4]
inductive Voldoening where
  | losseGegevens | gegevensbestand | rechtstreekseToegang
  deriving DecidableEq, Repr

@[artikel "39" 3, artikel "39" 4]
def Voldoening.vergelijkenMag (v : Voldoening) (maatregelenAmvb : Bool) : Bool := v == .rechtstreekseToegang && maatregelenAmvb

/-- Vergelijken zonder die maatregelen mag nooit. -/
theorem art39_lid4_maatregelen (v : Voldoening) : v.vergelijkenMag false = false := by cases v <;> rfl

/-- Een heel bestand krijgt een dienst van een informant zonder toestemming van de minister en zonder toets vooraf: art. 39
kent geen toestemmingsregel. Een aanbieder om dezelfde opgeslagen gegevens vragen kan alleen met een getoetste toestemming.
-/
theorem art39_zonderToestemming : (∀ b ∈ Bevoegdheid.alle, b.toestemmingslid.1 ≠ 39) ∧
    Bevoegdheid.opgeslagenGegevens.getoetst = true := by decide

/-! ## Art. 41: agenten -/

/-- Een instructie aan een agent die tot (medewerking aan) een strafbaar feit kan leiden (art. 41 lid 4–7). -/
@[artikel "41" 4]
structure Agentinstructie where
  /-- Lid 4: nodig voor een goede taakuitvoering of voor de veiligheid van de agent. -/
  noodzaak : Bool
  /-- Lid 6 onder a: de omstandigheden zijn aangegeven. -/
  omstandigheden : Bool
  /-- Lid 6 onder b: de wijze van uitvoering en de aard van de handelingen, voor zover te voorzien. -/
  wijzeVanUitvoering : Bool
  /-- Lid 7. -/
  schriftelijk : Bool
  deriving DecidableEq, Repr

@[artikel "41" 4, artikel "41" 6, artikel "41" 7]
def Agentinstructie.inOrde (i : Agentinstructie) : Bool :=
  i.noodzaak && i.omstandigheden && i.wijzeVanUitvoering && i.schriftelijk

/-- Art. 41 lid 4 en 5: mag de agent deze handeling verrichten? `brengtTot`: hij brengt een ander tot een strafbaar feit
waarop diens opzet niet al was gericht (uitlokking). -/
@[artikel "41" 4, artikel "41" 5]
def Agentinstructie.staatToe (i : Agentinstructie) (binnenInstructie brengtTot : Bool) : Bool :=
  i.inOrde && binnenInstructie && !brengtTot

/-- **Uitlokken mag nooit**, ook niet als de instructie het voorschrijft. -/
theorem art41_lid5_uitlokking (i : Agentinstructie) (b : Bool) : i.staatToe b true = false := by simp [Agentinstructie.staatToe]

/-- Wie een instructie krijgt. Art. 73 lid 4 en 5 laten ook maatregelen aan een agent of medewerker over. -/
@[artikel "41" 1, artikel "73" 4, artikel "73" 5]
inductive Uitvoerder where
  | agent | medewerkerDienst | ander
  deriving DecidableEq, Repr

/-- Art. 41 lid 4 en 73 lid 5: aan wie kan de dienst zo'n instructie geven? Aan een medewerker alleen voor een maatregel van
art. 73. -/
@[artikel "41" 1, artikel "41" 4, artikel "73" 4, artikel "73" 5]
def Uitvoerder.instructieMogelijk (u : Uitvoerder) (voorMaatregel : Bool) : Bool :=
  match u with
  | .agent => true
  | .medewerkerDienst => voorMaatregel
  | .ander => false

/-- Een eigen medewerker mag strafbare feiten dus alleen bij het treffen van maatregelen plegen, niet bij het verzamelen van
gegevens op grond van art. 41. -/
theorem art73_lid5_medewerker : Uitvoerder.medewerkerDienst.instructieMogelijk true = true ∧
    Uitvoerder.medewerkerDienst.instructieMogelijk false = false := by decide

/-- Art. 41 lid 3: een bestuursorgaan dat meewerkt aan een aangenomen identiteit. Er is een schriftelijke opdracht van de
minister nodig; wettelijke voorschriften die in de weg staan, wijken. -/
@[artikel "41" 3, artikel "15" 2]
def art41_lid3_voorschriftWijkt (schriftelijkeOpdrachtMinister staatInDeWeg : Bool) : Bool :=
  schriftelijkeOpdrachtMinister && staatInDeWeg

/-- Een mondelinge opdracht is niet genoeg. -/
theorem art41_lid3_schriftelijk (s : Bool) : art41_lid3_voorschriftWijkt false s = false := by cases s <;> rfl

/-! ## Art. 42: doorzoeken -/

/-- Art. 42 lid 1 onder a en lid 4: welke toestemmingsregel geldt voor het doorzoeken van deze plaats. -/
@[artikel "42" 1, artikel "42" 3, artikel "42" 4]
def doorzoekbevoegdheid (woning : Bool) : Bevoegdheid := if woning then .doorzoekenWoning else .doorzoeken

/-- Art. 42 lid 2: een gevonden voorwerp meenemen: voor beperkte tijd, als onderzoek ter plaatse onmogelijk is en het niet
lichter kan. -/
@[artikel "42" 2]
def art42_lid2_meenemen (noodzakelijk terPlaatseOnmogelijk lichterKan : Bool) : Bool :=
  noodzakelijk && terPlaatseOnmogelijk && !lichterKan

/-- Art. 42 lid 2: terugplaatsen is de regel, tenzij het belang van de dienst zich verzet of niemand er een redelijk belang
bij heeft. -/
@[artikel "42" 2, artikel "43" 5]
def art42_lid2_terugplaatsen (belangDienstVerzetZich redelijkBelang : Bool) : Bool := !belangDienstVerzetZich && redelijkBelang

/-- Art. 43 lid 5: na DNA-onderzoek wordt het voorwerp teruggeplaatst als dat volgens art. 42 lid 2 kan, en anders vernietigd. -/
@[artikel "43" 5]
def art43_lid5_voorwerpVernietigen (belangDienstVerzetZich redelijkBelang : Bool) : Bool :=
  !art42_lid2_terugplaatsen belangDienstVerzetZich redelijkBelang

/-- **Een voorwerp kan voorgoed verdwijnen zonder dat de eigenaar het hoort**: als het belang van de dienst zich tegen
terugplaatsen verzet, wordt het na DNA-onderzoek vernietigd. -/
theorem art43_lid5_nietTerug (r : Bool) : art43_lid5_voorwerpVernietigen true r = true := by cases r <;> rfl

/-- Meenemen kan niet als het ter plaatse kan, en een woning vraagt toestemming van de minister. -/
theorem art42_woning (n l : Bool) : art42_lid2_meenemen n false l = false ∧
    (doorzoekbevoegdheid true).verleners = [.minister] := by cases n <;> cases l <;> decide

/-! ## Art. 43: DNA -/

/-- Art. 43 lid 1: alleen vaststellen of verifiëren van een identiteit, door vergelijking van profielen. -/
@[artikel "43" 1]
inductive Dnadoel where
  | identiteitVaststellen | identiteitVerifieren
  /-- Bijvoorbeeld uiterlijke kenmerken, afkomst of ziekte. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 43 lid 1: het onderzoek gebeurt met celmateriaal op voorwerpen, niet met materiaal van het lichaam. -/
@[artikel "43" 1]
def art43_lid1_toegestaan (d : Dnadoel) (opVoorwerp : Bool) : Bool := d != .anders && opVoorwerp

/-- Art. 43 lid 6: het resultaat gebruiken. Voor een ander doel is nieuwe toestemming van de minister nodig. -/
@[artikel "43" 6]
def art43_lid6_gebruikToegestaan (zelfdeOnderzoek nieuweToestemming : Bool) : Bool := zelfdeOnderzoek || nieuweToestemming

/-- **Een resultaat waarvoor de toets vooraf nodig was, kan zonder nieuwe toets naar een derde.** Er is wel nieuwe
toestemming van de minister nodig. -/
theorem art43_lid6_geenToets :
    Bevoegdheid.dnaOnderzoek.getoetst = true ∧ Bevoegdheid.dnaVerdereVerwerking.getoetst = false ∧
      art43_lid6_gebruikToegestaan false false = false ∧ art43_lid1_toegestaan .anders true = false := by decide

/-- Art. 43 lid 8, 67 lid 3: een amvb moet eerst vier weken bij beide Kamers hebben gelegen. -/
@[artikel "43" 8, artikel "67" 3]
def voorhangVoldaan (overgelegd voordracht : Dag) : Bool := decide (overgelegd + weken 4 ≤ voordracht)

/-- Na 27 dagen is het nog te vroeg. -/
theorem voorhang_grens (d : Dag) : voorhangVoldaan d (d + 28) = true ∧ voorhangVoldaan d (d + 27) = false := by
  simp [voorhangVoldaan, weken]

/-! ## Art. 44: brieven -/

/-- Waar de zending is (art. 44 lid 4). -/
@[artikel "44" 4]
inductive Zending where
  | alInBezitDienst
  | bijPostOfVervoer
  deriving DecidableEq, Repr

/-- Art. 44 lid 4: een last per stuk, of voor een periode van ten hoogste drie maanden. `none`: een last per zending, zonder
periode. -/
@[artikel "44" 4]
def Zending.lastduur : Zending → Option Geldigheid
  | .alInBezitDienst => none
  | .bijPostOfVervoer => some Bevoegdheid.brievenOpenen.geldigheid

/-- Art. 44 lid 1 en 3: openen mag alleen met een last van de rechtbank, op verzoek van het hoofd van de dienst; die wordt
alleen gegeven als het noodzakelijk is. -/
@[artikel "44" 1, artikel "44" 3]
def art44_magOpenen (goedvinden : Bool) (last : Option Verlener) (noodzakelijk : Bool) : Bool :=
  goedvinden || (last == some .rechtbankDenHaag && noodzakelijk)

/-- Art. 44 lid 5–7: de instelling levert uit tegen een ontvangstbewijs aan een aangewezen, gelegitimeerde ambtenaar; de
dienst geeft de zending onverwijld terug. -/
@[artikel "44" 5, artikel "44" 6, artikel "44" 7]
structure Uitlevering where
  valtOnderLast : Bool
  aangewezenAmbtenaar : Bool
  gelegitimeerd : Bool
  ontvangstbewijs : Bool
  onverwijldTerug : Bool
  deriving DecidableEq, Repr

/-- Art. 44 lid 5 en 6: is de instelling gehouden de zending uit te leveren? -/
@[artikel "44" 5, artikel "44" 6]
def Uitlevering.plicht (u : Uitlevering) : Bool := u.valtOnderLast && u.aangewezenAmbtenaar && u.gelegitimeerd

/-- Art. 44 lid 5–7: is alles volgens de regels gegaan? -/
@[artikel "44" 5, artikel "44" 6, artikel "44" 7]
def Uitlevering.inOrde (u : Uitlevering) : Bool := u.plicht && u.ontvangstbewijs && u.onverwijldTerug

/-- Zonder last of legitimatie hoeft de instelling niets te geven. De minister kan geen brief laten openen, ook niet met een
getoetste toestemming. -/
theorem art44_zonderLast (u : Uitlevering) (h : u.valtOnderLast = false ∨ u.gelegitimeerd = false) (n : Bool) :
    u.plicht = false ∧ u.inOrde = false ∧ art44_magOpenen false (some .minister) n = false := by
  rcases h with h | h <;> simp [Uitlevering.plicht, Uitlevering.inOrde, h, art44_magOpenen]

/-- Een last voor zendingen bij de post duurt ten hoogste drie maanden; voor een brief die de dienst al heeft, is er een last
per stuk. -/
theorem art44_lid4_duur : Zending.lastduur .bijPostOfVervoer = some (.termijn (.maanden 3)) ∧
    Zending.lastduur .alInBezitDienst = none := by decide

/-! ## Art. 45: binnendringen -/

/-- Art. 45 lid 2: wat na het binnendringen mag. -/
@[artikel "45" 2]
inductive Hackhandeling where
  | beveiligingDoorbreken | ontsleutelvoorziening
  /-- Onder c: camera, volgmiddel of tap in het werk aanbrengen. -/
  | voorzieningVoorObservatieOfTap
  | gegevensOvernemen
  deriving DecidableEq, Repr

/-- Art. 45 lid 2 en 5: in het werk van een derde die zelf geen doelwit is, mag geen observatie- of tapvoorziening worden
aangebracht. -/
@[artikel "45" 2, artikel "45" 5]
def Hackhandeling.toegestaan (h : Hackhandeling) (werkVanDerde : Bool) : Bool :=
  !(werkVanDerde && h == .voorzieningVoorObservatieOfTap)

/-- **Een derde mag als tussenstap worden gehackt en zijn gegevens mogen worden overgenomen, maar hij mag niet via zijn eigen
apparaat worden afgeluisterd.** Ook voor hem is een getoetste toestemming van de minister nodig. -/
theorem art45_derde (h : Hackhandeling) :
    (h.toegestaan true = true ↔ h ≠ .voorzieningVoorObservatieOfTap) ∧
      Bevoegdheid.binnendringenViaDerde.verleners = [.minister] ∧ Bevoegdheid.binnendringenViaDerde.getoetst = true := by
  cases h <;> decide

/-- Art. 45 lid 6: alleen aangewezen ambtenaren voeren het uit; lid 7: na afloop gaat het hulpmiddel weg, of er komt een
verslag waarom dat niet kan. -/
@[artikel "45" 6, artikel "45" 7]
def art45_uitvoeringInOrde (doorAangewezene beeindigd hulpmiddelVerwijderd verslag : Bool) : Bool :=
  doorAangewezene && (!beeindigd || hulpmiddelVerwijderd || verslag)

/-- Achterlaten mag dus, mits er een verslag is; stilzwijgend achterlaten niet. -/
theorem art45_lid7_achterlaten : art45_uitvoeringInOrde true true false true = true ∧
    art45_uitvoeringInOrde true true false false = false := by decide

/-- Wat na de toestemming nieuw bekend wordt over dezelfde persoon of organisatie. -/
@[artikel "45" 8, artikel "47" 7]
inductive Uitbreiding where
  /-- Art. 45 lid 8: een ander apparaat, in de plaats van of als aanvulling op het eerste. -/
  | anderWerk (vervangtOfVultAan : Bool)
  /-- Art. 47 lid 7: een ander nummer of technisch kenmerk. -/
  | anderNummer
  deriving DecidableEq, Repr

/-- Art. 45 lid 8 en 47 lid 7: valt het nieuwe apparaat of nummer onder de lopende toestemming? -/
@[artikel "45" 8, artikel "47" 7]
def Uitbreiding.gedekt (u : Uitbreiding) (zelfdePersoonOfOrganisatie binnenDuur : Bool) : Bool :=
  zelfdePersoonOfOrganisatie && binnenDuur && match u with
    | .anderWerk v => v
    | .anderNummer => true

/-- **De toestemming volgt de persoon, niet het apparaat.** Een nieuwe telefoon vraagt geen nieuwe toets, een andere persoon
wel. -/
theorem uitbreiding_volgtPersoon (u : Uitbreiding) (d : Bool) :
    u.gedekt false d = false ∧ Uitbreiding.anderNummer.gedekt true true = true ∧
      (Uitbreiding.anderWerk true).gedekt true true = true := by
  cases u <;> cases d <;> simp [Uitbreiding.gedekt]

end Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017
