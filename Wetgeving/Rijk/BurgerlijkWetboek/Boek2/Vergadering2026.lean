import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.BvVergadering

/-!
# Burgerlijk Wetboek Boek 2: oproepen en op afstand vergaderen volgens het recht tot en met 2026, en de overgang

Bron: BWBR0003045, toestand 1 juli 2026 (<https://wetten.overheid.nl/BWBR0003045/2026-07-01>), en het overgangsrecht in art. IV van de Wet digitale algemene vergadering privaatrechtelijke rechtspersonen
(Stb. 2026, 161, <https://zoek.officielebekendmakingen.nl/stb-2026-161.html>, in werking op 1 januari 2027 door Stb. 2026, 259).

Dit oude recht telt nog voor een oproeping van vóór 2027 en voor een vergadering in 2027 die de rechtspersoon volgens de oude regels wil houden. De labels noemen het artikel waarin de oude tekst stond.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Oude statuten en oude besluiten (art. IV lid 2, 3 en 5 Stb. 2026, 161) -/

/-- Art. IV lid 3: een statutenbepaling die naar een oud wetsartikel verwijst of het weergeeft, "wordt geacht een verwijzing naar of een weergave van deze wet in te houden", tenzij dat niet past bij haar strekking. -/
def art_IV_lid3_statuten (pastNietBijStrekking : Bool) : Vergaderversie := if pastNietBijStrekking then .tot2027 else .vanaf2027

/-- Art. IV lid 5: een bepaling in de statuten van een vereniging of vereniging van eigenaars over elektronisch stemmen of meepraten geldt ook "wanneer de algemene vergadering uitsluitend toegankelijk is langs elektronische
weg", tenzij dat niet past bij haar strekking of bij art. 5:127 lid 4. Bij een hybride vergadering gold zij al. -/
def art_IV_lid5_geldt (v : Toegangsvorm) (pastNietBijStrekkingOf5_127 : Bool) : Bool := v == .hybride || (v == .digitaal && !pastNietBijStrekkingOf5_127)

/-- Een besluit uit een vergadering die alleen digitaal was, terwijl dat nog niet mocht (art. IV lid 2). -/
structure OudDigitaalBesluit where
  vergadering : Dag
  /-- Onder a: de vergadering is gehouden volgens paragraaf 4 van de vervallen Tijdelijke wet COVID-19 Justitie en Veiligheid (Stb. 2020, 124). -/
  volgensCovidwet : Bool := true
  /-- Onder b: "alle onmiddellijk belanghebbenden die zich op de vernietigbaarheid of nietigheid hadden kunnen beroepen, de handeling voordien als geldig hebben aangemerkt". -/
  allenZagenGeldig : Bool := true
  /-- Onder c: "reeds verkregen rechten van derden worden geëerbiedigd". -/
  rechtenDerdenGeeerbiedigd : Bool := true
  deriving DecidableEq, Repr

/-- Art. IV lid 2: de algemene vergadering kan de nietigheid of vernietigbaarheid (art. 2:14 en 2:15) van dit besluit wegnemen. De vergadering was "tussen 1 februari 2023 en het moment van inwerkingtreding"; lezing: 1 februari telt mee. -/
def OudDigitaalBesluit.herstelbaar (b : OudDigitaalBesluit) : Bool :=
  decide (Datum.nr ⟨2023, 2, 1⟩ ≤ b.vergadering ∧ b.vergadering < digitaleVergaderingVanaf) && b.volgensCovidwet && b.allenZagenGeldig && b.rechtenDerdenGeeerbiedigd

/-- **Een besluit uit een online vergadering van 2024 kan de algemene vergadering alsnog redden, een besluit uit 2027 niet**, en ook niet als iemand er al bezwaar tegen had. -/
theorem art_IV_lid2_redden : let b : OudDigitaalBesluit := { vergadering := Datum.nr ⟨2024, 5, 1⟩ }
    b.herstelbaar = true ∧ ({ b with vergadering := digitaleVergaderingVanaf } : OudDigitaalBesluit).herstelbaar = false ∧ ({ b with vergadering := digitaleVergaderingVanaf - 1 } : OudDigitaalBesluit).herstelbaar = true ∧
    ({ b with vergadering := Datum.nr ⟨2023, 2, 1⟩ } : OudDigitaalBesluit).herstelbaar = true ∧ ({ b with vergadering := Datum.nr ⟨2023, 1, 31⟩ } : OudDigitaalBesluit).herstelbaar = false ∧
    ({ b with allenZagenGeldig := false } : OudDigitaalBesluit).herstelbaar = false ∧ ({ b with volgensCovidwet := false } : OudDigitaalBesluit).herstelbaar = false ∧ ({ b with rechtenDerdenGeeerbiedigd := false } : OudDigitaalBesluit).herstelbaar = false := by
  decide +kernel

/-- **Oude statuten lopen mee met de nieuwe wet, tenzij dat niet bij hun strekking past** (art. IV lid 3). Een bepaling van een vereniging over online stemmen geldt zo ook als de vergadering alleen digitaal is (lid 5). -/
theorem art_IV_oudeStatuten :
    art_IV_lid3_statuten false = .vanaf2027 ∧ art_IV_lid3_statuten true = .tot2027 ∧ art_IV_lid5_geldt .digitaal false = true ∧ art_IV_lid5_geldt .digitaal true = false ∧ art_IV_lid5_geldt .hybride true = true ∧ art_IV_lid5_geldt .fysiek false = false := by decide

/-! ## Oproepen volgens het oude recht -/

/-- Art. 2:41 lid 5 tot en met 2026: een vereniging kon elektronisch oproepen "indien een lid of afgevaardigde hiermee instemt", naar het adres "dat door hem voor dit doel is bekend gemaakt", tenzij de statuten anders bepaalden. -/
@[artikel "2:41" 5]
def art2_41_magElektronischOproepen2026 (stemdeIn leesbaar reproduceerbaar opgegevenAdres statutenAnders : Bool) : Bool :=
  stemdeIn && leesbaar && reproduceerbaar && opgegevenAdres && !statutenAnders

/-- Art. 2:41 lid 5: een e-mail met een leesbaar en reproduceerbaar bericht telt als oproeping van deze dag. -/
@[artikel "2:41" 5]
def art2_41_lid5_geldig (stemdeIn opgegevenAdres zijnAdres statutenAnders : Bool) (opgeroepen vergadering : Dag) (kiestOud : Bool) : Bool :=
  (oproepingsversie opgeroepen vergadering kiestOud).kies (art2_41_magElektronischOproepen2026 stemdeIn true true opgegevenAdres statutenAnders) (art2_41_magElektronischOproepen true true zijnAdres statutenAnders)

/-- Art. 2:113 lid 5 tot en met 2026: hij wordt volgens de statuten via internet opgeroepen. -/
@[artikel "2:113" 5]
def Opgeroepene.perWebsite2026 (o : Opgeroepene) : Bool := o.statutenWebsite && (!o.opNaam || o.certificaathouder)

/-- Art. 2:113 lid 2–6 tot en met 2026: op deze manier kon hij worden opgeroepen. Buiten de beurs was dat de krant, en internet alleen als de statuten dat zeiden; een e-mail vroeg zijn instemming en het adres dat hij voor dit doel opgaf. -/
@[artikel "2:113" 2, artikel "2:113" 3, artikel "2:113" 4, artikel "2:113" 5, artikel "2:111" 1]
def Opgeroepene.kan2026 (o : Opgeroepene) (m : Oproepmiddel) : Bool :=
  match o.vormRechter with
  | some r => m == r
  | none => match m with
    | .landelijkDagblad => !o.notering.beurs && !o.perBrief && !o.perWebsite2026
    | .brief => o.perBrief
    | .email stemdeIn leesbaar opgegeven _ => stemdeIn && leesbaar && opgegeven && !o.statutenGeenEmail && (o.opNaam || o.certificaathouder)
    | .website => o.perWebsite2026 || (o.notering.beurs && !o.perBrief)

/-- Art. 2:113 tot en met 2026: met deze middelen samen was hij goed opgeroepen; bij een beursvennootschap altijd ook op internet (lid 6 oud). -/
@[artikel "2:113" 2, artikel "2:113" 3, artikel "2:113" 4, artikel "2:113" 5, artikel "2:111" 1]
def Opgeroepene.goedOpgeroepen2026 (o : Opgeroepene) (middelen : List Oproepmiddel) : Bool :=
  middelen.any o.kan2026 && (o.vormRechter.isSome || !o.notering.beurs || middelen.contains .website)

/-- Art. 2:113: hij is op deze dag goed opgeroepen, volgens het recht dat daarvoor geldt. -/
@[artikel "2:113" 2, artikel "2:113" 4]
def Opgeroepene.goedOpgeroepenOp (o : Opgeroepene) (middelen : List Oproepmiddel) (opgeroepen vergadering : Dag) (kiestOud : Bool) : Bool :=
  (oproepingsversie opgeroepen vergadering kiestOud).kies (o.goedOpgeroepen2026 middelen) (o.goedOpgeroepen middelen)

/-- Art. 2:223 tot en met 2026: zo kon iemand bij een bv worden opgeroepen: per brief (op de beurs: op internet), of per e-mail met zijn instemming aan het adres dat hij voor dit doel opgaf. -/
@[artikel "2:223" 1, artikel "2:223" 2, artikel "2:187"]
def art2_223_kan2026 (notering : Notering) (statutenGeenEmail : Bool) (m : Oproepmiddel) : Bool := match m with
  | .email stemdeIn leesbaar opgegeven _ => stemdeIn && leesbaar && opgegeven && !statutenGeenEmail
  | _ => art2_223_kan notering statutenGeenEmail m

/-- Art. 2:223: bij een bv is hij op deze dag goed opgeroepen, volgens het recht dat daarvoor geldt. Een door de rechter bepaalde vorm hoort hier niet bij. -/
@[artikel "2:223" 1, artikel "2:223" 2, artikel "2:187"]
def art2_223_goedOpgeroepenOp (notering : Notering) (statutenGeenEmail : Bool) (middelen : List Oproepmiddel) (opgeroepen vergadering : Dag) (kiestOud : Bool) : Bool :=
  (oproepingsversie opgeroepen vergadering kiestOud).kies
    (middelen.any (art2_223_kan2026 notering statutenGeenEmail) && (!VervangenBvRegel.wijzeVanOproepen.nvRegelGeldt notering || middelen.contains .website))
    (art2_223_goedOpgeroepen notering statutenGeenEmail none middelen)

/-- **Een e-mail aan wie nooit ja zei tegen e-mail, roept sinds 1 januari 2027 goed op en op 31 december 2026 nog niet**: bij de nv, de bv en de vereniging. Een nv mag sindsdien ook zonder regel in de statuten op haar website oproepen. -/
theorem oproepenPerEmail2027 : let oud := Datum.nr ⟨2026, 12, 31⟩; let nieuw := Datum.nr ⟨2027, 1, 1⟩; let v := Datum.nr ⟨2027, 2, 1⟩
    let mail := Oproepmiddel.email false true false; let o : Opgeroepene := { opNaam := true }
    o.goedOpgeroepenOp [mail] oud v false = false ∧ o.goedOpgeroepenOp [mail] nieuw v false = true ∧ o.goedOpgeroepenOp [mail] nieuw v true = false ∧
    o.goedOpgeroepenOp [.website] oud v false = false ∧ o.goedOpgeroepenOp [.website] nieuw v false = true ∧ o.goedOpgeroepenOp [.landelijkDagblad] oud v false = true ∧
    art2_223_goedOpgeroepenOp .geen false [mail] oud v false = false ∧ art2_223_goedOpgeroepenOp .geen false [mail] nieuw v false = true ∧ art2_223_goedOpgeroepenOp .geen false [.brief] oud v false = true ∧
    art2_41_lid5_geldig false false true false oud v false = false ∧ art2_41_lid5_geldig false false true false nieuw v false = true := by decide +kernel

/-- **Wie tot en met 2026 goed was opgeroepen, is dat met dezelfde middelen ook onder het nieuwe recht**, behalve als de e-mail naar een adres ging dat niet meer van hem is. -/
theorem Opgeroepene.nieuwIsRuimer (o : Opgeroepene) (l : List Oproepmiddel) (h : ∀ i e a z, Oproepmiddel.email i e a z ∈ l → z = true) (g : o.goedOpgeroepen2026 l = true) : o.goedOpgeroepen l = true := by
  simp only [Opgeroepene.goedOpgeroepen2026, Opgeroepene.goedOpgeroepen, Bool.and_eq_true, List.any_eq_true] at g ⊢
  obtain ⟨⟨m, hm, hk⟩, hw⟩ := g
  refine ⟨⟨m, hm, ?_⟩, hw⟩
  cases hv : o.vormRechter with
  | some r => simpa [Opgeroepene.kan2026, Opgeroepene.kan, hv] using hk
  | none =>
    cases m with
    | landelijkDagblad => simp_all [Opgeroepene.kan2026, Opgeroepene.kan]
    | brief => simpa [Opgeroepene.kan2026, Opgeroepene.kan, hv] using hk
    | email i e a z => have := h i e a z hm; simp_all [Opgeroepene.kan2026, Opgeroepene.kan]
    | website =>
      simp only [Opgeroepene.kan2026, Opgeroepene.kan, hv, Opgeroepene.perWebsite2026, Opgeroepene.perBrief] at hk ⊢
      revert hk; cases o.opNaam <;> cases o.certificaathouder <;> cases o.statutenBrief <;> cases o.statutenWebsite <;> cases o.notering.beurs <;> decide

/-- **Of de mail nog naar een oud adres ging, kon onder het oude recht niet uitmaken, onder het nieuwe wel**: toen telde het opgegeven adres, nu het adres van de houder. -/
theorem oudAdres2027 : let o : Opgeroepene := { opNaam := true }; let m := Oproepmiddel.email true true true false
    o.goedOpgeroepen2026 [m] = true ∧ o.goedOpgeroepen [m] = false := by decide

/-- Art. 2:114 lid 1 en 4 tot en met 2026: de oproeping van een nv was volledig. De procedure voor deelname op afstand hoefde alleen een beursvennootschap te noemen (onder d oud). -/
@[artikel "2:114" 1, artikel "2:114" 4]
def art2_114_volledig2026 (notering : Notering) (elektronischeDeelname verwijstNaarKantoor : Bool) (vermeld : List Oproepgegeven) : Bool :=
  ([Oproepgegeven.plaatsEnTijd] ++ (if verwijstNaarKantoor && !notering.beurs then [] else [Oproepgegeven.onderwerpen, .procedureVolmacht]) ++
    if notering.beurs then Oproepgegeven.websiteadres :: (if elektronischeDeelname then [Oproepgegeven.procedureElektronisch] else []) else []).all vermeld.contains

/-- Art. 2:114 lid 1 en 4: de oproeping van deze dag is volledig, volgens het recht dat daarvoor geldt. -/
@[artikel "2:114" 1, artikel "2:114" 4]
def art2_114_volledigOp (notering : Notering) (elektronischeDeelname verwijstNaarKantoor : Bool) (vermeld : List Oproepgegeven) (opgeroepen vergadering : Dag) (kiestOud : Bool) : Bool :=
  (oproepingsversie opgeroepen vergadering kiestOud).kies (art2_114_volledig2026 notering elektronischeDeelname verwijstNaarKantoor vermeld) (art2_114_volledig notering elektronischeDeelname verwijstNaarKantoor vermeld)

/-- **Een gewone nv die op 31 december 2026 opriep, hoefde niet te zeggen hoe je online meedoet; een dag later wel.** Een beursvennootschap moest dat altijd al. -/
theorem art2_114_procedure2027 : let l := [Oproepgegeven.plaatsEnTijd, .onderwerpen, .procedureVolmacht, .procedureDeelname, .websiteadres]; let oud := Datum.nr ⟨2026, 12, 31⟩; let v := Datum.nr ⟨2027, 2, 15⟩; let b := Notering.gereglementeerdeMarkt
    art2_114_volledigOp .geen true false l oud v false = true ∧ art2_114_volledigOp .geen true false l (oud + 1) v false = false ∧ art2_114_volledigOp .geen true false l (oud + 1) v true = true ∧ art2_114_volledigOp b true false l oud v false = false ∧
    art2_114_volledig2026 b true false (.procedureElektronisch :: l) = true ∧ art2_114_volledig2026 b false false [.plaatsEnTijd, .onderwerpen, .procedureVolmacht, .websiteadres] = true ∧ art2_114_volledig2026 b false true [.plaatsEnTijd, .websiteadres] = false ∧ art2_114_volledig2026 .geen false true [.plaatsEnTijd] = true ∧
    art2_114_volledig2026 .geen false false [.plaatsEnTijd, .onderwerpen] = false ∧ art2_114_volledig2026 b false false [.plaatsEnTijd, .onderwerpen, .procedureVolmacht] = false := by decide +kernel

/-! ## Op afstand vergaderen volgens het oude recht -/

/-- Art. 2:38 lid 6, 7 en 9 tot en met 2026: een stemgerechtigde kon elektronisch stemmen als de statuten dat bepaalden, hij te identificeren was, de vergadering rechtstreeks kon volgen en kon stemmen, en kon meepraten als de statuten dat vroegen.
Alleen digitaal vergaderen kende de wet niet. -/
@[artikel "2:38" 6, artikel "2:38" 7, artikel "2:38" 9]
def art2_38_elektronisch2026 (statutenStaanToe meepratenVereist : Bool) (m : Vergadermiddel) (metStemrecht : Bool) (voorwaarden : List Communicatievoorwaarde) : Bool :=
  statutenStaanToe && m.identificeert && m.volgt && (m.stemt || !metStemrecht) && (!meepratenVereist || m.beraadslaagt) && voorwaarden.all (·.houdtNietTegen)

-- Art. 2:117a lid 1, 2 en 4 en 2:227a lid 1, 2 en 4 stelden tot en met 2026 bij de nv en de bv dezelfde eisen.
attribute [artikel "2:117a" 1, artikel "2:117a" 2, artikel "2:227a" 1, artikel "2:227a" 2] art2_38_elektronisch2026

/-- Art. 2:227a lid 3 en 2:187 tot en met 2026: een voorwaarde gold bij een bv. Op de beurs kwam art. 2:117a lid 3 in de plaats, zodat zij ook redelijk en noodzakelijk moest zijn. -/
@[artikel "2:227a" 3, artikel "2:187"]
def Toegangsvoorwaarde.geldtBv2026 (t : Toegangsvoorwaarde) (n : Notering) : Bool := if n.beurs then t.geldt n else t.inStatutenZelf || t.inOproeping

/-- Art. 2:117a en 2:227a: een aandeelhouder kan op deze dag op afstand meedoen aan een vergadering van een nv of bv, volgens het recht dat daarvoor geldt. Lezing: een regel in de statuten die nu een hybride vergadering toelaat, telt onder het oude recht als de regel dat aandeelhouders elektronisch
konden deelnemen. `meepratenVereist`: de statuten eisten dat (lid 2 oud). -/
@[artikel "2:117a" 1, artikel "2:117a" 3, artikel "2:227a" 1, artikel "2:227a" 3]
def opAfstandOp (bv : Bool) (t : Toegangsregeling) (meepratenVereist : Bool) (n : Notering) (overJaarrekening : Bool) (v : Toegangsvorm) (m : Vergadermiddel) (voorwaarden : List (Toegangsvoorwaarde × Bool)) (vergadering : Dag) (kiestOud : Bool) : Bool :=
  (toegangsversie vergadering kiestOud).kies
    (v == .hybride && art2_38_elektronisch2026 (t.statuten.contains .hybride) meepratenVereist m true [] && voorwaarden.all fun (w, voldaan) => voldaan || !(if bv then w.geldtBv2026 n else w.geldt n))
    (if bv then art2_227a_kanMeedoen t n overJaarrekening v m true voorwaarden else art2_117a_kanMeedoen t n overJaarrekening v m true voorwaarden)

/-- **Een vennootschap kan haar livestream met stemknop nog heel 2027 blijven gebruiken, als zij voor het oude recht kiest.** Alleen digitaal vergaderen kan dan niet. Vanaf 2028 moet iedereen kunnen meepraten. -/
theorem livestream2027 (bv : Bool) : let t : Toegangsregeling := { statuten := [.hybride, .digitaal] }; let stream : Vergadermiddel := { tweezijdigBeeldEnGeluid := false, beraadslaagt := false }
    let f (v : Toegangsvorm) (m : Vergadermiddel) := opAfstandOp bv t false .geen false v m []; let mei := Datum.nr ⟨2027, 5, 28⟩; let later := Datum.nr ⟨2028, 1, 1⟩
    f .hybride stream mei true = true ∧ f .hybride stream mei false = false ∧ f .hybride stream later true = false ∧ f .digitaal {} mei true = false ∧ f .digitaal {} mei false = true ∧
    opAfstandOp bv t true .geen false .hybride stream [] mei true = false ∧ f .hybride { stream with stemt := false } mei true = false ∧ f .hybride { stream with volgt := false } mei true = false ∧ f .hybride { stream with identificeert := false } mei true = false ∧
    opAfstandOp bv {} false .geen false .hybride stream [] mei true = false := by
  cases bv <;> decide +kernel

/-- **Een onnodige eis telde bij een beurs-bv tot en met 2026 niet, en sinds 2027 wel** (art. 2:187 noemt art. 2:117a lid 3 niet meer). Bij een beurs-nv telt hij nooit. -/
theorem beurseis2027 : let t : Toegangsregeling := { statuten := [.hybride] }; let eis : Toegangsvoorwaarde := ⟨false, true, true⟩; let b := Notering.gereglementeerdeMarkt; let f (bv : Bool) (n : Notering) := opAfstandOp bv t false n false .hybride {} [(eis, false)]
    let oud := Datum.nr ⟨2026, 12, 31⟩
    f true b oud false = true ∧ f true b (oud + 1) false = false ∧ f false b oud false = true ∧ f false b (oud + 1) false = true ∧ f true .geen oud false = false := by decide +kernel

/-- Art. 2:38 en 2:53a: een lid kan op deze dag op afstand meedoen aan een vergadering van een vereniging, coöperatie of onderlinge, volgens het recht dat daarvoor geldt. Tot en met 2026 golden art. 2:38 lid 6, 7 en 9 ook voor de coöperatie, want art. 2:53a lid 1 zonderde ze niet uit. `oudeStatuten`: de statuten lieten elektronisch
stemmen toe; `nieuweStatuten`: wat zij over deze vorm bepalen. -/
@[artikel "2:38" 6, artikel "2:53a" 1, artikel "2:53a" 3]
def ledenOpAfstandOp (cooperatie oudeStatuten meepratenVereist : Bool) (nieuweStatuten : Option Bool) (gemachtigd : Bool) (v : Toegangsvorm) (m : Vergadermiddel) (voorwaarden : List Communicatievoorwaarde) (vergadering : Dag) (kiestOud : Bool) : Bool :=
  (toegangsversie vergadering kiestOud).kies (v == .hybride && art2_38_elektronisch2026 oudeStatuten meepratenVereist m true voorwaarden)
    (if cooperatie then art2_53a_lid3_opAfstand (if nieuweStatuten == some true then [v] else []) v m true voorwaarden else art2_38_opAfstand nieuweStatuten gemachtigd v m true voorwaarden)

/-- **Een vereniging zonder regel in de statuten kon in 2026 niet online laten stemmen; sinds 2027 is een machtiging van de leden genoeg.** Voor een coöperatie niet. Wie in 2027 voor het oude recht kiest, heeft nog steeds de statuten nodig. -/
theorem ledenOnline2027 : let oud := Datum.nr ⟨2026, 12, 31⟩; let f (c os g : Bool) := ledenOpAfstandOp c os false none g .hybride {} []
    f false false true oud false = false ∧ f false false true (oud + 1) false = true ∧ f false false true (oud + 1) true = false ∧ f false true false oud false = true ∧ f true true false oud false = true ∧ f true false true (oud + 1) false = false ∧
    ledenOpAfstandOp true false false (some true) false .digitaal {} [] (oud + 1) false = true ∧ ledenOpAfstandOp false true false none true .digitaal {} [] oud false = false := by decide +kernel

end Wetgeving.BurgerlijkWetboek
