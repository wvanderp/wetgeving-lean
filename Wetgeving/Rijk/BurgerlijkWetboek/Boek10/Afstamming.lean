import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Afstamming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek10.HuwelijkBetrekkingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek10.HuwelijkVoltrekking

/-!
# Burgerlijk Wetboek Boek 10, titel 5: afstamming (art. 10:92 t/m 10:101)

Bron: BWBR0030068, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0030068/2026-07-01>

De Overeenkomst van Brussel 1962 (art. 10:94 lid 3) en die van Rome 1970 (art. 10:98) hebben geen map; wat zij meebrengen, is invoer. Of een
recht iets toelaat, kent of eist, is invoer: het vreemde recht staat niet in Lean.

Gekozen lezingen, met de andere erbij:
- Art. 10:95 lid 1: van de vier aanknopingen geldt de eerste waaronder de erkenning mogelijk is; is zij nergens mogelijk, dan de laatste: de
  gewone verblijfplaats van de man.
- Art. 10:95 lid 3: eist bij meer nationaliteiten geen van die rechten toestemming, dan het eerste. Andere lezing: de tekst wijst dan niets aan.
- Art. 10:101 lid 2 onder a: "niet bevoegd" zijn de gronden van art. 1:204 lid 1 die de erkenner en het kind zelf betreffen (huwelijksbeletsel,
  jonger dan zestien, al twee ouders). Toestemming valt onder onderdeel b, dat een ander recht aanwijst.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- De cascade van art. 10:92 lid 1 en 2, 10:97 lid 1 en 2 en 10:99 lid 1 en 3: de enige gedeelde nationaliteit, anders de staat waar beiden hun
gewone verblijfplaats hebben, anders die van het kind. -/
@[artikel "10:92" 1, artikel "10:92" 2, artikel "10:97" 2, artikel "10:99" 3]
def afstammingsrecht (a b kind : Nationaliteiten) : Option Staat :=
  gemeenschappelijkeNationaliteit a b <|> gemeenschappelijkeVerblijfplaats a b <|> kind.verblijfplaats

/-- Twee gedeelde nationaliteiten tellen niet; dan de gedeelde verblijfsstaat, en anders die van het kind. -/
theorem art10_92_cascade :
    let k : Nationaliteiten := { staten := [], verblijfplaats := some "K" }
    afstammingsrecht { staten := ["A"], verblijfplaats := some "C" } { staten := ["A", "B"], verblijfplaats := some "D" } k = some "A" ∧
    afstammingsrecht { staten := ["A", "B"], verblijfplaats := some "C" } { staten := ["A", "B"], verblijfplaats := some "C" } k = some "C" ∧
    afstammingsrecht { staten := ["A"], verblijfplaats := some "C" } { staten := ["B"], verblijfplaats := some "D" } k = some "K" := by decide

/-- Art. 10:92 lid 3: het tijdstip is de geboorte, of de ontbinding van het huwelijk of partnerschap als die eerder was. -/
@[artikel "10:92" 3]
def art10_92_lid3_peil (geboorte : Dag) (ontbinding : Option Dag) : Dag :=
  match ontbinding with
  | some o => min o geboorte
  | none => geboorte

/-- Een ontbinding na de geboorte verschuift het tijdstip niet. -/
theorem art10_92_lid3 (g : Dag) : art10_92_lid3_peil (g + 10) (some g) = g ∧ art10_92_lid3_peil g (some (g + 10)) = g ∧
    art10_92_lid3_peil g none = g := by
  refine ⟨?_, ?_, rfl⟩ <;> simp [art10_92_lid3_peil]

/-! ## Ontkenning (art. 10:93) -/

/-- Art. 10:93 lid 1 en 2: de gerechtelijke ontkenning volgt het recht van art. 10:92. Kan zij daar niet of niet meer, dan kan de rechter in het
belang van het kind op gezamenlijk verzoek van de ouders en het kind een ander recht van art. 10:92, het recht van de verblijfplaats van het kind
bij de ontkenning, of het Nederlandse recht toepassen (`gekozen`). -/
@[artikel "10:93" 1, artikel "10:93" 2]
def art10_93_recht (afstamming : Staat) (mogelijk belangKind gezamenlijkVerzoek : Bool) (andere : List Staat) (kindBijOntkenning : Staat)
    (gekozen : Option Staat) : Staat :=
  match gekozen with
  | some s =>
    if !mogelijk && belangKind && gezamenlijkVerzoek && (andere.contains s || s == kindBijOntkenning || s == nederland) then s else afstamming
  | none => afstamming

/-- **Alleen als het recht van art. 10:92 geen weg biedt, mag de rechter uitwijken,** en dan alleen naar de genoemde rechten. -/
theorem art10_93_lid2_uitwijk :
    art10_93_recht "A" false true true ["B"] "K" (some "B") = "B" ∧ art10_93_recht "A" false true true ["B"] "K" (some "K") = "K" ∧
    art10_93_recht "A" false true true [] "K" (some nederland) = nederland ∧ art10_93_recht "A" false true true ["B"] "K" (some "Z") = "A" ∧
    art10_93_recht "A" true true true ["B"] "K" (some "B") = "A" ∧ art10_93_recht "A" false false true ["B"] "K" (some "B") = "A" ∧
    art10_93_recht "A" false true false ["B"] "K" (some "B") = "A" := by decide

/-- Art. 10:93 lid 3: in deze procedure geldt altijd art. 1:212 (bijzondere curator), welk recht ook op de ontkenning zelf geldt. -/
@[artikel "10:93" 3]
def art10_93_lid3_curator (_recht : Staat) (zaakVanAfstamming belanghebbende : Bool) (geboren op : Datum) (meerderjarigVerklaard : Bool) :
    Bool :=
  art1_212_bijzondereCurator zaakVanAfstamming belanghebbende geboren op meerderjarigVerklaard

/-- **Ook onder vreemd recht krijgt het kind de bijzondere curator.** -/
theorem art10_93_lid3_ongeacht (r s : Staat) (a b : Bool) (g o : Datum) (m : Bool) :
    art10_93_lid3_curator r a b g o m = art10_93_lid3_curator s a b g o m := rfl

/-- Art. 10:93 lid 4: de ontkenning door de moeder bij de ambtenaar volgt het recht van art. 10:92. Zij kan alleen als de levende partner toestemt
en tegelijk een band met een andere persoon ontstaat; de leden 1 en 2 blijven gelden (`volgensRecht`: het recht kent zo'n verklaring). -/
@[artikel "10:93" 4]
def art10_93_lid4_kan (volgensRecht partnerInLeven partnerStemtToe andereBandTegelijk : Bool) : Bool :=
  volgensRecht && (!partnerInLeven || partnerStemtToe) && andereBandTegelijk

/-- **Zonder nieuwe afstammingsband geen ontkenning, en de levende partner moet instemmen;** is die overleden, dan niet. -/
theorem art10_93_lid4_voorwaarden : art10_93_lid4_kan true true true true = true ∧ art10_93_lid4_kan true true false true = false ∧
    art10_93_lid4_kan true false false true = true ∧ art10_93_lid4_kan true true true false = false ∧
    art10_93_lid4_kan false true true true = false := by decide

/-! ## Geboorte buiten huwelijk (art. 10:94) -/

/-- Art. 10:94 lid 1 en 2: de band tussen moeder en kind ontstaat door de geboorte als een van haar nationale rechten (op het tijdstip van de
geboorte) dat meebrengt, en in elk geval als zij haar gewone verblijfplaats in Nederland heeft. `brengtMee`: dat recht, invoer. -/
@[artikel "10:94" 1, artikel "10:94" 2]
def art10_94_moederschap (moeder : Nationaliteiten) (brengtMee : Staat → Bool) : Bool :=
  moeder.verblijfplaats == some nederland || moeder.staten.any brengtMee

/-- Art. 10:94 lid 3: de Overeenkomst van Brussel van 1962 blijft voorgaan. -/
@[artikel "10:94" 3]
def art10_94_lid3_brussel (brussel : Option Bool) (moeder : Nationaliteiten) (brengtMee : Staat → Bool) : Bool :=
  art10_1_voorrang brussel (art10_94_moederschap moeder brengtMee)

/-- **Woont de moeder in Nederland, dan is zij moeder, wat haar nationale rechten ook zeggen,** tenzij de Overeenkomst anders beslist. Een
ander van haar nationaliteiten kan volstaan. -/
theorem art10_94_grenzen :
    art10_94_moederschap { staten := ["A"], verblijfplaats := some nederland } (fun _ => false) = true ∧
    art10_94_moederschap { staten := ["A", "B"], verblijfplaats := some "C" } (· == "B") = true ∧
    art10_94_moederschap { staten := ["A"], verblijfplaats := some "C" } (fun _ => false) = false ∧
    art10_94_lid3_brussel (some false) { staten := ["A"], verblijfplaats := some nederland } (fun _ => true) = false := by decide

/-! ## Erkenning (art. 10:95 en 10:96) -/

/-- Art. 10:95 lid 1 en 4: welk recht de bevoegdheid en de voorwaarden van de erkenning beheerst, op het tijdstip van de erkenning. Eerst de
nationale rechten van de man, dan de verblijfplaats van het kind, dan de nationale rechten van het kind, telkens het eerste waaronder erkenning
kan (`mogelijk`, invoer); anders de verblijfplaats van de man. -/
@[artikel "10:95" 1, artikel "10:95" 4]
def art10_95_recht (man kind : Nationaliteiten) (mogelijk : Staat → Bool) : Option Staat :=
  (man.staten ++ kind.verblijfplaats.toList ++ kind.staten).find? mogelijk <|> man.verblijfplaats

/-- **De volgorde: man, verblijfplaats kind, nationaliteit kind, verblijfplaats man.** -/
theorem art10_95_volgorde :
    let man : Nationaliteiten := { staten := ["M", "N"], verblijfplaats := some "W" }
    let kind : Nationaliteiten := { staten := ["K"], verblijfplaats := some "V" }
    art10_95_recht man kind (fun _ => true) = some "M" ∧ art10_95_recht man kind (· == "N") = some "N" ∧
    art10_95_recht man kind (fun s => s == "V" || s == "K") = some "V" ∧ art10_95_recht man kind (· == "K") = some "K" ∧
    art10_95_recht man kind (fun _ => false) = some "W" := by decide

/-- Art. 10:95 lid 2: de akte en de latere vermelding noemen het toegepaste recht. -/
@[artikel "10:95" 2]
def art10_95_lid2_akte (toegepast : Staat) (akteNoemt : Option Staat) : Bool := akteNoemt == some toegepast

/-- Een akte zonder recht, of met een ander, voldoet niet. -/
theorem art10_95_lid2 : art10_95_lid2_akte "A" (some "A") = true ∧ art10_95_lid2_akte "A" (some "B") = false ∧
    art10_95_lid2_akte "A" none = false := by decide

/-- Art. 10:95 lid 3 en 4: het recht van de toestemming van de moeder, of van het kind (`p`). Nederlander: Nederlands recht. Anders een nationaal
recht dat toestemming eist (`eist`); kent dat recht de erkenning niet (`kent`), dan het recht van de gewone verblijfplaats. -/
@[artikel "10:95" 3, artikel "10:95" 4]
def art10_95_lid3_recht (p : Nationaliteiten) (eist kent : Staat → Bool) : Option Staat :=
  if p.staten.contains nederland then some nederland
  else match p.staten.find? eist <|> p.staten.head? with
    | some s => if kent s then some s else p.verblijfplaats
    | none => p.verblijfplaats

/-- **Een Nederlandse moeder of kind: altijd Nederlands recht,** ook met een andere nationaliteit. Anders het recht dat toestemming eist. -/
theorem art10_95_lid3_volgorde :
    let p : Nationaliteiten := { staten := ["A", "B"], verblijfplaats := some "V" }
    art10_95_lid3_recht { staten := ["A", nederland] } (· == "A") (fun _ => true) = some nederland ∧
    art10_95_lid3_recht p (· == "B") (fun _ => true) = some "B" ∧ art10_95_lid3_recht p (fun _ => false) (fun _ => true) = some "A" ∧
    art10_95_lid3_recht p (· == "B") (fun _ => false) = some "V" := by decide

/-- Art. 10:96: de vernietiging: bevoegdheid en voorwaarden volgens het recht van art. 10:95 lid 1, de toestemming volgens dat van lid 3. Uitkomst:
die twee rechten. -/
@[artikel "10:96"]
def art10_96_rechten (man kind toestemmer : Nationaliteiten) (mogelijk eist kent : Staat → Bool) : Option Staat × Option Staat :=
  (art10_95_recht man kind mogelijk, art10_95_lid3_recht toestemmer eist kent)

/-- **Vernietiging volgt de aanknoping van de erkenning,** per onderdeel. -/
theorem art10_96_zelfdeRechten :
    art10_96_rechten { staten := ["M"] } { staten := ["K"] } { staten := ["T"] } (fun _ => true) (fun _ => true) (fun _ => true)
      = (some "M", some "T") := by decide

/-! ## Gerechtelijke vaststelling van ouderschap (art. 10:97) -/

/-- Wat art. 10:97 lid 3 bij overlijden van de persoon of de moeder vraagt: de gegevens op het tijdstip van overlijden. -/
structure Overlijdensgegevens where
  persoon : Nationaliteiten
  moeder : Nationaliteiten
  deriving DecidableEq, Repr

/-- Art. 10:97 lid 1 tot en met 3: de cascade van art. 10:92 op het tijdstip van het verzoek. Is de persoon of de moeder dan overleden, dan
de gedeelde nationaliteit bij het overlijden, anders de gedeelde verblijfplaats op dat tijdstip, anders de verblijfplaats van het kind bij het
verzoek. -/
@[artikel "10:97" 1, artikel "10:97" 2, artikel "10:97" 3]
def art10_97_recht (persoon moeder kind : Nationaliteiten) (overleden : Option Overlijdensgegevens) : Option Staat :=
  match overleden with
  | some o => afstammingsrecht o.persoon o.moeder kind
  | none => afstammingsrecht persoon moeder kind

/-- **Na een overlijden telt de stand bij het overlijden, niet die bij het verzoek;** de verblijfplaats van het kind blijft die bij het verzoek. -/
theorem art10_97_lid3_overleden :
    let o : Overlijdensgegevens := ⟨{ staten := ["O"] }, { staten := ["O"] }⟩
    art10_97_recht { staten := ["N"] } { staten := ["N"] } { staten := [], verblijfplaats := some "K" } (some o) = some "O" ∧
    art10_97_recht { staten := ["N"] } { staten := ["N"] } { staten := [], verblijfplaats := some "K" } none = some "N" := by decide

/-! ## Wettiging (art. 10:98) -/

/-- Is het huwelijk van de ouders geldig voltrokken volgens art. 10:30 (in Nederland) of art. 10:31 (daarbuiten)? -/
inductive Ouderhuwelijk where
  | inNederland (v : Voltrekker) (eenPartijNlNationaliteit nlRechtInAcht volgensZendstaat : Bool)
  | buitenNederland (h : BuitenlandsHuwelijk)

def Ouderhuwelijk.geldig : Ouderhuwelijk → Bool
  | .inNederland v a b c => art10_30_toegelaten v a b c
  | .buitenNederland h => art10_31_rechtsgeldig h

/-- Art. 10:98 lid 1 tot en met 3: wettiging volgens de Overeenkomst van Rome (`volgensRome`), en anders volgens het recht van de verblijfplaats
van het kind (`volgensVerblijfsrecht`). Niet als een ouder Nederlander is en het huwelijk niet geldig volgens art. 10:30 en 10:31 is
voltrokken. -/
@[artikel "10:98" 1, artikel "10:98" 2, artikel "10:98" 3]
def art10_98_gewettigd (volgensRome volgensVerblijfsrecht eenOuderNederlander : Bool) (h : Ouderhuwelijk) : Bool :=
  !(eenOuderNederlander && !h.geldig) && (volgensRome || volgensVerblijfsrecht)

/-- **Is een ouder Nederlander en het huwelijk niet geldig, dan helpt geen van beide wegen.** -/
theorem art10_98_lid3 (r v : Bool) (h : Ouderhuwelijk) (hg : h.geldig = false) : art10_98_gewettigd r v true h = false := by
  simp [art10_98_gewettigd, hg]

/-- **Een van beide wegen is genoeg,** en het huwelijk hoeft alleen geldig te zijn als een ouder Nederlander is. -/
theorem art10_98_wegen :
    let ongeldig : Ouderhuwelijk := .inNederland .ander false true true
    let geldig : Ouderhuwelijk := .inNederland .ambtenaarBurgerlijkeStand false true false
    art10_98_gewettigd true false false ongeldig = true ∧ art10_98_gewettigd false true false ongeldig = true ∧
    art10_98_gewettigd true false true geldig = true ∧ art10_98_gewettigd false false false geldig = false := by decide

/-- Art. 10:98 lid 4: het tijdstip van het huwelijk, of bij een beslissing van een autoriteit dat van het verzoek. -/
@[artikel "10:98" 4]
def art10_98_lid4_peil (huwelijk : Dag) (verzoekBijAutoriteit : Option Dag) : Dag := verzoekBijAutoriteit.getD huwelijk

/-- Bij wettiging door een beslissing telt het verzoek, niet het huwelijk. -/
theorem art10_98_lid4 (h v : Dag) : art10_98_lid4_peil h none = h ∧ art10_98_lid4_peil h (some v) = v := ⟨rfl, rfl⟩

/-! ## De inhoud van de betrekkingen (art. 10:99) -/

/-- Art. 10:99 lid 1 tot en met 3: de cascade voor twee ouders; staat alleen het moederschap vast, dan de gedeelde nationaliteit van moeder en
kind, anders de verblijfplaats van het kind. -/
@[artikel "10:99" 1, artikel "10:99" 2, artikel "10:99" 3]
def art10_99_recht (moeder : Nationaliteiten) (vader : Option Nationaliteiten) (kind : Nationaliteiten) : Option Staat :=
  match vader with
  | some v => afstammingsrecht moeder v kind
  | none => gemeenschappelijkeNationaliteit moeder kind <|> kind.verblijfplaats

/-- **Met alleen een moeder telt haar verblijfplaats niet,** ook al delen zij die met het kind niet. -/
theorem art10_99_lid2 :
    let m : Nationaliteiten := { staten := ["M"], verblijfplaats := some "W" }
    art10_99_recht m none { staten := ["K"], verblijfplaats := some "V" } = some "V" ∧
    art10_99_recht m none { staten := ["M"], verblijfplaats := some "V" } = some "M" ∧
    art10_99_recht m (some { staten := ["F"], verblijfplaats := some "W" }) { staten := ["K"], verblijfplaats := some "V" } = some "W" := by
  decide

/-! ## Erkenning van buitenlandse beslissingen en akten (art. 10:100 en 10:101) -/

/-- Een buitenlandse rechterlijke beslissing over afstamming. -/
structure Afstammingsbeslissing where
  onherroepelijk : Bool
  /-- Lid 1 onder a. -/
  kennelijkOnvoldoendeAanknoping : Bool := false
  /-- Lid 1 onder b. -/
  kennelijkGeenBehoorlijkeRechtspleging : Bool := false
  /-- Lid 1 onder c, om een andere reden dan lid 2. -/
  strijdOpenbareOrde : Bool := false
  /-- Lid 2: er is een ander recht toegepast dan deze titel zou aanwijzen. -/
  anderRechtToegepast : Bool := false
  /-- Lid 3: onverenigbaar met een onherroepelijke Nederlandse beslissing over dezelfde betrekkingen. -/
  strijdMetNederlandse : Bool := false
  deriving DecidableEq, Repr

/-- Art. 10:100 lid 1 tot en met 3: van rechtswege erkend. Lid 2: alleen een ander toegepast recht is geen strijd met de openbare orde. -/
@[artikel "10:100" 1, artikel "10:100" 2, artikel "10:100" 3]
def Afstammingsbeslissing.erkend (b : Afstammingsbeslissing) : Bool :=
  b.onherroepelijk && !b.kennelijkOnvoldoendeAanknoping && !b.kennelijkGeenBehoorlijkeRechtspleging && !b.strijdOpenbareOrde &&
    !b.strijdMetNederlandse

/-- **Een ander toegepast recht hindert niet; een Nederlandse beslissing gaat voor.** -/
theorem art10_100_grenzen :
    Afstammingsbeslissing.erkend { onherroepelijk := true, anderRechtToegepast := true } = true ∧
    Afstammingsbeslissing.erkend { onherroepelijk := false } = false ∧
    Afstammingsbeslissing.erkend { onherroepelijk := true, kennelijkOnvoldoendeAanknoping := true } = false ∧
    Afstammingsbeslissing.erkend { onherroepelijk := true, kennelijkGeenBehoorlijkeRechtspleging := true } = false ∧
    Afstammingsbeslissing.erkend { onherroepelijk := true, strijdOpenbareOrde := true } = false ∧
    Afstammingsbeslissing.erkend { onherroepelijk := true, strijdMetNederlandse := true } = false := by decide

/-- Art. 10:100 lid 4: de Overeenkomst van Rome over wettiging gaat voor. -/
@[artikel "10:100" 4]
def art10_100_lid4_uitkomst (rome : Option Bool) (b : Afstammingsbeslissing) : Bool := art10_1_voorrang rome b.erkend

/-- De Overeenkomst kan erkennen wat art. 10:100 weigert. -/
theorem art10_100_lid4 (b : Afstammingsbeslissing) : art10_100_lid4_uitkomst (some true) b = true ∧ art10_100_lid4_uitkomst none b = b.erkend :=
  ⟨rfl, rfl⟩

/-- Een buitenlandse akte waarbij afstamming is vastgesteld of gewijzigd. -/
structure Afstammingsakte where
  /-- Opgemaakt door een bevoegde instantie volgens de plaatselijke voorschriften. -/
  stuk : Buitenlandsstuk
  /-- Lid 2 onder a: een Nederlander erkende met deze akte, en dit was de erkenning naar Nederlands recht. -/
  nederlandseErkenning : Option Erkenning := none
  /-- Lid 2 onder b: voldaan aan de toestemmingseisen van het recht van art. 10:95 lid 3. -/
  toestemmingVoldaan : Bool := true
  /-- Lid 2 onder c. -/
  schijnhandeling : Bool := false
  beoordeling : Afstammingsbeslissing := { onherroepelijk := true }

/-- De erkenner was naar Nederlands recht bevoegd: geen van de gronden van art. 1:204 lid 1 onder a, b en e. -/
@[artikel "10:101" 2]
def art10_101_bevoegd (e : Erkenning) : Bool :=
  !e.gebreken.contains .huwelijksbeletsel && !e.gebreken.contains .jongerDanZestien && !e.gebreken.contains .tweeOuders

/-- Art. 10:101 lid 1 en 2: art. 10:100 lid 1 onder b en c, lid 2 en 3 gelden ook voor akten; en de openbare orde verzet zich in elk geval in de
gevallen van lid 2. -/
@[artikel "10:101" 1, artikel "10:101" 2]
def Afstammingsakte.erkend (a : Afstammingsakte) : Bool :=
  a.stuk.geldig && !a.beoordeling.kennelijkGeenBehoorlijkeRechtspleging && !a.beoordeling.strijdOpenbareOrde &&
    !a.beoordeling.strijdMetNederlandse && a.nederlandseErkenning.all art10_101_bevoegd && a.toestemmingVoldaan && !a.schijnhandeling

/-- **De akte kent geen toets op aanknoping** (lid 1 onder a geldt niet), maar wel de vier weigeringen van lid 2. -/
theorem art10_101_grenzen :
    let a : Afstammingsakte := { stuk := {}, beoordeling := { onherroepelijk := false, kennelijkOnvoldoendeAanknoping := true } }
    a.erkend = true ∧ { a with schijnhandeling := true }.erkend = false ∧ { a with toestemmingVoldaan := false }.erkend = false ∧
    { a with stuk := { bevoegdeInstantie := false } }.erkend = false := by decide

/-- **Een Nederlander die hier niet had kunnen erkennen, omdat hij jonger dan zestien is, krijgt de akte niet erkend,** ook niet als zij daar
geldig is. Ontbrekende toestemming telt niet onder a. -/
theorem art10_101_lid2_nederlander :
    let e : Erkenning := { leeftijdErkenner := 15, leeftijdKind := 1, toestemmingOuder := { wijze := .bijAkte } }
    let a : Afstammingsakte := { stuk := {}, nederlandseErkenning := some e }
    a.erkend = false ∧ { a with nederlandseErkenning := some { e with leeftijdErkenner := 16 } }.erkend = true ∧
    art10_101_bevoegd { e with leeftijdErkenner := 16, toestemmingOuder := { wijze := .geen } } = true := by decide

/-- Art. 10:101 lid 3: de Overeenkomst van Rome gaat ook hier voor. -/
@[artikel "10:101" 3]
def art10_101_lid3_uitkomst (rome : Option Bool) (a : Afstammingsakte) : Bool := art10_1_voorrang rome a.erkend

theorem art10_101_lid3 (a : Afstammingsakte) : art10_101_lid3_uitkomst (some false) a = false ∧ art10_101_lid3_uitkomst none a = a.erkend :=
  ⟨rfl, rfl⟩

/-! ## Overgangsrecht (art. 10:102) -/

/-- Art. 10:102: de afdeling geldt voor betrekkingen die na 1 januari 2003 zijn vastgesteld of gewijzigd, en voor de erkenning van na die dag
buitenslands vastgestelde of gewijzigde. `vastgesteld`: de dag daarvan. -/
@[artikel "10:102"]
def art10_102_geldt (vastgesteld : Datum) : Bool := decide ((⟨2003, 1, 1⟩ : Datum).nr < vastgesteld.nr)

/-- Op 1 januari 2003 zelf nog niet. -/
theorem art10_102_grens : art10_102_geldt ⟨2003, 1, 1⟩ = false ∧ art10_102_geldt ⟨2003, 1, 2⟩ = true := by decide

end Wetgeving.BurgerlijkWetboek
