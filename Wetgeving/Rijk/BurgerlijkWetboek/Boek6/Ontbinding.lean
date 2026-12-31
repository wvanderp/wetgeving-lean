import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Bezit
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.ElektronischeVorm
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Tekortkoming

/-!
# Burgerlijk Wetboek Boek 6: ontbinding van een wederkerige overeenkomst (art. 6:265–6:279)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

Bedragen in centen. Of een tekortkoming de ontbinding rechtvaardigt, is een open norm en dus invoer. De termijnen staan in `Boek3/Verjaring.lean` (art. 3:311).
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Het recht om te ontbinden (art. 6:265 en 6:266) -/

/-- Art. 6:265 en 6:266: kan de wederpartij op dag `d` ontbinden? `gerechtvaardigd`: de tekortkoming is, gezien haar bijzondere aard of geringe betekenis, zwaar genoeg. `tijdelijkOnmogelijk`: nakomen kan nu niet, later wel.
Schuld is niet nodig. Kan de schuldenaar nog nakomen, dan moet hij eerst in verzuim zijn (lid 2) of moet het tekort al vaststaan (art. 6:80). Is de schuldeiser zelf in verzuim, dan alleen als nakomen in die tijd onmogelijk werd door
slechte zorg van de schuldenaar (art. 6:266 lid 2). -/
@[artikel "6:265" 1, artikel "6:265" 2, artikel "6:266" 1, artikel "6:266" 2]
def Tekortkoming.magOntbinden (t : Tekortkoming) (d : Dag) (gerechtvaardigd : Bool) (tijdelijkOnmogelijk : Bool := false) : Bool :=
  gerechtvaardigd && t.openstaand d &&
    if t.schuldeiser.any (·.op d) then t.onmogelijk.any fun o => decide (o.sinds ≤ d) && t.schuldeiser.any (·.op o.sinds) && o.zorgTekort
    else t.isOnmogelijk d || (tijdelijkOnmogelijk && decide (t.opeisbaar ≤ d)) || t.inVerzuim d || t.vervroegd d

/-- **Overmacht beschermt tegen schadevergoeding, niet tegen ontbinding.** Verbrandt de gehuurde feestzaal buiten ieders schuld, dan kan de huurder van de overeenkomst af, maar krijgt hij geen schadevergoeding. -/
theorem art6_265_overmacht (o : Dag) : let t : Tekortkoming := { opeisbaar := o, onmogelijk := some { sinds := o } }
    t.magOntbinden o true = true ∧ t.schadeplichtig o = false := by
  simp [Tekortkoming.magOntbinden, Tekortkoming.schadeplichtig, Tekortkoming.isOnmogelijk, Tekortkoming.openstaand, Tekortkoming.onmogelijkheidToegerekend, Tekortkoming.verzuimLoopt, Oorzaak.toerekenbaar, Option.filter]

/-- **Zonder ingebrekestelling meestal geen ontbinding.** Kan de ander nog nakomen en is er geen verzuim, dan is ontbinden te vroeg, hoe ernstig het ook is. -/
theorem art6_265_lid2_teVroeg (t : Tekortkoming) (d : Dag) (g : Bool) (hv : t.inVerzuim d = false) (ho : t.onmogelijk = none) (hw : t.vervroeging = none) : t.magOntbinden d g = false := by
  simp [Tekortkoming.magOntbinden, Tekortkoming.isOnmogelijk, Tekortkoming.vervroegd, hv, ho, hw]

/-- **Een gat in de wet: vertraging buiten schuld, terwijl nakomen wel kan.** Voor verzuim is toerekening nodig (art. 6:81) en voor ontbinding is dan verzuim nodig (art. 6:265 lid 2). Letterlijk kan de schuldeiser dan niets, hoe lang het ook duurt en
hoe vaak hij ook aanmaant. -/
theorem art6_265_vertragingBuitenSchuld (t : Tekortkoming) (d : Dag) (g : Bool) (h : t.oorzaak.toerekenbaar = false) (ho : t.onmogelijk = none) (hw : t.vervroeging = none) :
    t.magOntbinden d g = false ∧ t.schadeplichtig d = false :=
  ⟨art6_265_lid2_teVroeg t d g (by simp [Tekortkoming.inVerzuim, Tekortkoming.verzuimLoopt, h]) ho hw, t.art6_74_overmacht d h ho⟩

/-- **Kan de ander tijdelijk niet nakomen, dan is ontbinden mogelijk zonder ingebrekestelling en zonder schuld, maar pas vanaf de leverdatum.** Een te kleine tekortkoming rechtvaardigt het nooit. -/
theorem art6_265_tijdelijk (o d : Dag) (t : Tekortkoming) (k : Bool) : let staking : Tekortkoming := { opeisbaar := o }
    (staking.magOntbinden d true true = true ↔ o ≤ d) ∧ staking.magOntbinden d true false = false ∧ t.magOntbinden d false k = false := by
  simp [Tekortkoming.magOntbinden, Tekortkoming.openstaand, Tekortkoming.isOnmogelijk, Tekortkoming.inVerzuim, Tekortkoming.verzuimLoopt, Tekortkoming.vervroegd]

/-- **Wie zelf in verzuim is, kan niet ontbinden**, tenzij de ander intussen slecht op de prestatie paste en die daardoor onmogelijk werd. -/
theorem art6_266_eigenVerzuim (t : Tekortkoming) (s : Schuldeisersverzuim) (d : Dag) (g k : Bool) (hs : t.schuldeiser = some s) (h : s.op d = true) (hz : t.onmogelijk.all (!·.zorgTekort) = true) :
    t.magOntbinden d g k = false := by
  cases ho : t.onmogelijk <;> simp_all [Tekortkoming.magOntbinden]

/-- De uitzondering van art. 6:266 lid 2 bestaat echt: de koper haalt zijn paard niet op, en de verkoper laat het verhongeren. -/
theorem art6_266_lid2_paard : let t (zorg : Bool) : Tekortkoming :=
      { opeisbaar := 10, schuldeiser := some { grond := .verhindering true true, van := 11 }, onmogelijk := some { sinds := 20, zorgTekort := zorg } }
    (t true).magOntbinden 20 true = true ∧ (t true).schadeplichtig 20 = true ∧ (t false).magOntbinden 20 true = false ∧ (t false).schadeplichtig 20 = false := by decide

/-! ## Hoe en tot wanneer (art. 6:267 en 6:268) -/

/-- Hoe wordt ontbonden. -/
@[artikel "6:267" 1, artikel "6:267" 2]
inductive Ontbindingswijze where
  | verklaring (vorm : Verklaringsvorm) (bezorging : Bezorging)
  /-- Lid 1, tweede zin: alleen als de overeenkomst zelf elektronisch tot stand kwam. -/
  | elektronisch (overeenkomstElektronisch : Bool) (vorm : ElektronischeVorm) (bezorging : Bezorging)
  /-- Lid 2: door de rechter, op vordering. -/
  | uitspraak (op : Dag)
  deriving DecidableEq, Repr

/-- Art. 6:267: de dag waarop de overeenkomst is ontbonden, als de bevoegdheid er is; `none`: de verklaring werkt niet. -/
@[artikel "6:267" 1, artikel "6:267" 2]
def Ontbindingswijze.op : Ontbindingswijze → Option Dag
  | .verklaring v b => if v.voldoet true then b.werktOp else none
  | .elektronisch e v b => if e && v.alsSchriftelijk then b.werktOp else none
  | .uitspraak d => some d

/-- **Een koop aan de balie ontbind je met een brief, een webaankoop kan met een e-mail.** Bellen of wegblijven is nooit genoeg. -/
theorem art6_267_vorm (d : Dag) : let b : Bezorging := ⟨some d, d, false, none⟩; let mail : ElektronischeVorm := ⟨true, true, true, true⟩
    (Ontbindingswijze.verklaring .schriftelijk b).op = some d ∧ (Ontbindingswijze.elektronisch true mail b).op = some d ∧ (Ontbindingswijze.elektronisch false mail b).op = none ∧
    (Ontbindingswijze.verklaring .mondeling b).op = none ∧ (Ontbindingswijze.verklaring .gedraging b).op = none := by
  simp [Ontbindingswijze.op, Verklaringsvorm.voldoet, Bezorging.werktOp, ElektronischeVorm.alsSchriftelijk]

/-- Art. 6:268 met art. 3:311 lid 1: kan op dag `d` nog buiten de rechter om worden ontbonden? Na de verjaring alleen nog als verweer. `bekend`: de dag waarop de schuldeiser de tekortkoming kende. -/
@[artikel "6:268"]
def art6_268_nogMogelijk (bekend : Option Dag) (tekortkoming d : Dag) (alsVerweer : Bool) : Bool := alsVerweer || (Vordering.ontbindingOfHerstel bekend tekortkoming).laatsteDag.all (d ≤ ·)

/-- **Na vijf jaar kun je niet meer ontbinden om je geld terug te krijgen, wel om niet te hoeven betalen.** Bekend op 1 maart 2021. -/
theorem art6_268_vijfJaar : let b := Datum.nr ⟨2021, 3, 1⟩
    art6_268_nogMogelijk (some b) b (Datum.nr ⟨2026, 3, 1⟩) false = true ∧ art6_268_nogMogelijk (some b) b (Datum.nr ⟨2026, 3, 2⟩) false = false ∧
    art6_268_nogMogelijk (some b) b (Datum.nr ⟨2026, 3, 2⟩) true = true := by decide +kernel

/-! ## De gevolgen (art. 6:269–6:272, 6:274 en 6:276) -/

/-- Art. 6:269: werkt een aanbod om alsnog na te komen? Niet meer als het kwam nadat de ontbinding was gevorderd, en de rechter die uitspreekt. Verder werkt ontbinding niet terug. -/
@[artikel "6:269"]
def art6_269_aanbodWerkt (aanbod gevorderd : Dag) (uitgesproken : Bool) : Bool := !(uitgesproken && decide (gevorderd < aanbod))

/-- **Alsnog leveren tijdens de rechtszaak redt de overeenkomst niet**, als de rechter de ontbinding uitspreekt. Leeskeuze: een aanbod op de dag van de vordering zelf is nog op tijd. -/
theorem art6_269_tijdensProces (v : Dag) : art6_269_aanbodWerkt (v + 1) v true = false ∧ art6_269_aanbodWerkt (v + 1) v false = true ∧ art6_269_aanbodWerkt v v true = true := by simp [art6_269_aanbodWerkt]

/-- Een prestatie tegen een prijs, met wat er al is gebeurd. -/
@[artikel "6:270", artikel "6:271"]
structure Ruil where
  prijs : Nat
  betaald : Nat
  /-- Het aantal delen dat de prestatie telt, zoals stoelen of maanden. -/
  delen : Nat
  geleverd : Nat
  deriving DecidableEq, Repr

/-- Art. 6:270: na ontbinding van `weg` delen is de prijs naar evenredigheid lager. Bij gelijke delen; naar boven afgerond op hele centen. -/
@[artikel "6:270"]
def Ruil.prijsNa (r : Ruil) (weg : Nat) : Nat := (r.prijs * (r.delen - weg) + (r.delen - 1)) / r.delen

/-- Art. 6:271: wat na ontbinding van `weg` delen terug moet: geld dat boven de nieuwe prijs is betaald, en geleverde delen boven wat blijft. Verplichtingen die nog niet waren nagekomen, vervallen. Leeskeuze: de niet geleverde delen vallen het eerst weg. -/
@[artikel "6:270", artikel "6:271"]
def Ruil.ongedaan (r : Ruil) (weg : Nat) : Nat × Nat := (r.betaald - r.prijsNa weg, r.geleverd - (r.delen - weg))

/-- **Bij volledige ontbinding gaat alles terug, en hoeft niemand nog iets te leveren of te betalen.** -/
theorem art6_271_allesTerug (r : Ruil) (h : 0 < r.delen) : r.prijsNa r.delen = 0 ∧ r.ongedaan r.delen = (r.betaald, r.geleverd) := by
  have : r.prijsNa r.delen = 0 := by simp only [Ruil.prijsNa, Nat.sub_self, Nat.mul_zero, Nat.zero_add]; exact Nat.div_eq_of_lt (by omega)
  simp [Ruil.ongedaan, this]

/-- **Vier van de zes stoelen gekregen: ontbind voor twee en betaal twee derde.** De koper houdt de vier stoelen en krijgt van zijn € 600 er € 200 terug. -/
theorem art6_270_stoelen : let r : Ruil := ⟨60000, 60000, 6, 4⟩
    r.prijsNa 2 = 40000 ∧ r.ongedaan 2 = (20000, 0) ∧ r.ongedaan 6 = (60000, 4) := by decide

/-- Art. 6:271 met art. 3:311 lid 2: de laatste dag om teruggave te vorderen, vijf jaar na de ontbinding. -/
@[artikel "6:271"]
def Ontbindingswijze.teruggaveUiterlijk (o : Ontbindingswijze) : Option Dag := o.op.bind fun d => (Vordering.ongedaanmaking d).laatsteDag

/-- **Een ontbinding die niet werkt, geeft ook geen recht op teruggave.** Een geldige van 29 december 2026 geeft tot en met 29 december 2031. -/
theorem art6_271_termijn (b : Bezorging) : let d := Datum.nr ⟨2026, 12, 29⟩
    (Ontbindingswijze.verklaring .mondeling b).teruggaveUiterlijk = none ∧ (Ontbindingswijze.uitspraak d).teruggaveUiterlijk = some (Datum.nr ⟨2031, 12, 29⟩) :=
  ⟨rfl, by decide +kernel⟩

/-- Art. 6:272: kan een prestatie niet terug, zoals een geverfde muur, dan komt haar waarde bij ontvangst ervoor in de plaats. Voldeed zij niet, dan hoogstens wat zij voor de ontvanger echt waard was. -/
@[artikel "6:272" 1, artikel "6:272" 2]
def art6_272_waarde (beantwoordde : Bool) (waarde werkelijkeWaarde : Nat) : Nat := if beantwoordde then waarde else min waarde werkelijkeWaarde

/-- Art. 6:276: een onbekwame geeft alleen terug wat hem echt voordeel gaf of in de macht van zijn vertegenwoordiger kwam. -/
@[artikel "6:276"]
def art6_276_onbekwame (onbekwaam : Bool) (terug voordeelOfBijVertegenwoordiger : Nat) : Nat := if onbekwaam then min terug voordeelOfBijVertegenwoordiger else terug

/-- **Voor waardeloos werk hoeft niet te worden betaald**, en een kind dat het geld verspeelde, geeft niets terug. -/
theorem art6_272_waardeloos (w t : Nat) : art6_272_waarde false w 0 = 0 ∧ art6_272_waarde true w 0 = w ∧ art6_276_onbekwame true t 0 = 0 ∧ art6_276_onbekwame false t 0 = t := by
  simp [art6_272_waarde, art6_276_onbekwame]

/-- Art. 6:273: de ontvanger moet vanaf het moment waarop deze redelijkerwijs rekening
moet houden met ontbinding ervoor zorgen dat de ongedaanmaking mogelijk blijft. -/
@[artikel "6:273"]
def art6_273_zorgplicht (ontvangen : Dag) (rekeningHoudenVanaf : Option Dag) (d : Dag) : Bool :=
  decide (ontvangen ≤ d) && rekeningHoudenVanaf.any (· ≤ d)

/-- Art. 6:273, tweede zin: bij een tekortkoming bij de ongedaanmaking geldt art. 6:78
overeenkomstig. Ook bij overmacht kan een voordeel daardoor aan de wederpartij toekomen. -/
@[artikel "6:273"]
def art6_273_vergoeding (toegerekend : Bool) (schade voordeel : Nat)
    (redelijkMaximum : Option Nat := none) (verminderingen : List VerminderingVerrijking := []) : Nat :=
  art6_78_vergoeding toegerekend schade voordeel 0 redelijkMaximum verminderingen

/-- De zorgplicht begint pas als zowel de prestatie is ontvangen als ontbinding
redelijkerwijs voorzienbaar is. Bij overmacht begrenst art. 6:212 de vergoeding. -/
theorem art6_273_zorgEnVoordeel :
    art6_273_zorgplicht 3 (some 6) 5 = false ∧ art6_273_zorgplicht 3 (some 6) 6 = true ∧
    art6_273_zorgplicht 7 (some 6) 6 = false ∧ art6_273_zorgplicht 3 none 6 = false ∧
    art6_273_vergoeding false 5000 4000 (some 3000) = art6_212_vergoeding 5000 4000 (some 3000) ∧
    art6_273_vergoeding false 5000 4000 (some 3000) = 3000 := by decide

/-- Art. 6:274: de eerste dag waarop de ontvanger met de teruggave in verzuim is. Nam hij de prestatie te kwader trouw aan terwijl ontbinding dreigde, dan vanaf de ontvangst; anders volgens de gewone regels (`gewoon`). -/
@[artikel "6:274"]
def art6_274_verzuimVanaf (dreigdeOntbinding teKwaderTrouw : Bool) (ontvangen : Dag) (gewoon : Option Dag) : Option Dag := if dreigdeOntbinding && teKwaderTrouw then some ontvangen else gewoon

/-- **Wie nog snel een aanbetaling int terwijl hij weet dat het misgaat, betaalt rente vanaf die dag**; wie te goeder trouw is, pas na een ingebrekestelling. -/
theorem art6_274_aanbetaling (o : Dag) (g : Option Dag) : art6_274_verzuimVanaf true true o g = some o ∧ art6_274_verzuimVanaf true false o g = g ∧ art6_274_verzuimVanaf false true o g = g := ⟨rfl, rfl, rfl⟩

/-- Art. 6:275: bij ongedaanmaking worden de afgifte van vruchten en vergoeding
van kosten en schade afgerekend met art. 3:120–3:124. Voor een houder telt zijn verhouding
tot degene voor wie hij hield. De uitkomst is wat hij afgeeft en wat hij vergoed krijgt. -/
@[artikel "6:275"]
def art6_275_afrekening (rekening : Bezitsrekening) (teGoederTrouw : Bool)
    (houder : Option Houdersverhouding := none) (beperking : Option Vergoedingsbeperking := none) : Nat × Nat :=
  (rekening.afTeGeven teGoederTrouw,
    (rekening.vergoedingenVan teGoederTrouw houder beperking).totaal)

/-- Hoe het na art. 6:275 met de vergoeding en de afgifte afloopt. -/
@[artikel "6:275"]
structure Ongedaanmakingsafrekening where
  vergoeding : Bezittersvergoeding
  magAfgifteOpschorten : Bool
  moetMeewerkenAanOverdracht : Bool
  deriving DecidableEq, Repr

/-- Art. 6:275 met 3:120 lid 3, 3:122 en 3:123: voor veranderingen die de ontvanger wegneemt, krijgt hij
geen vergoeding. Wat overblijft van de vergoeding van art. 3:120, geeft hem te goeder trouw het recht de afgifte op te
schorten, tot het goed op kosten van de rechthebbende aan hem is overgedragen. Leeskeuze: net als bij
art. 3:120 lid 3 geven kosten van na het inroepen (art. 3:121) dat recht niet. `vergoeding`: volgens
`Bezitsrekening.vergoedingenVan`. -/
@[artikel "6:275"]
def art6_275_afwikkeling (teGoederTrouw : Bool) (vergoeding : Bezittersvergoeding) (veranderingen : List AangebrachteVerandering)
    (overdrachtAangeboden : Bool) (overdracht : Option Overdracht) : Ongedaanmakingsafrekening :=
  let (rest, meewerken) := art3_122_overdracht (art3_123_vergoeding teGoederTrouw vergoeding veranderingen) overdrachtAangeboden overdracht
  { vergoeding := rest, magAfgifteOpschorten := art3_120_magOpschorten teGoederTrouw rest, moetMeewerkenAanOverdracht := meewerken }

/-- Bij ongedaanmaking houdt een ontvanger te goeder trouw de eerdere vruchten. Voor
een houder begrenst art. 3:124 de vergoeding uit art. 3:120, en vruchten die hij afdroeg gaan er niet af.
De rechter kan haar beperken. Een ontvanger te kwader trouw moet ook de eerdere vruchten afdragen volgens art. 3:121. -/
theorem art6_275_vruchtenEnKosten :
    let rekening : Bezitsrekening :=
      { vruchtenVoorInroepen := 250, vruchtenNaInroepen := 100, kosten := 600 }
    art6_275_afrekening rekening true = (100, 350) ∧
    art6_275_afrekening rekening true (some ⟨200, 0⟩) =
      (rekening.afTeGeven true, art3_124_vergoedingHouder rekening true ⟨200, 0⟩) ∧
    art6_275_afrekening rekening true (some ⟨200, 0⟩) = (100, 200) ∧
    art6_275_afrekening rekening true (some ⟨900, 250⟩) = (100, 600) ∧
    art6_275_afrekening rekening true none (some ⟨true, 50⟩) = (100, 50) ∧
    art6_275_afrekening rekening true (some ⟨200, 0⟩) (some ⟨true, 50⟩) = (100, 50) ∧
    art6_275_afrekening rekening false = (350, 0) := by decide

/-- **Een aanbod tot overdracht maakt de afgifte nog niet opeisbaar, de overdracht zelf bevrijdt van de
vergoeding** (art. 3:122). De ontvanger moet aan het aanbod wel meewerken. Neemt hij weg wat hij
aanbracht en herstelt hij de zaak, dan vervalt de vergoeding daarvoor; zonder herstel mag wegnemen niet. Te kwader trouw is dat niet anders.
Heeft hij alleen kosten van na het inroepen, dan moet hij het goed afgeven en zijn geld apart vorderen. -/
theorem art6_275_overdrachtEnWegnemen :
    let o : Overdracht := { goed := voorbeeldFiets, levering := .bezitsverschaffing }
    let keuken (herstelt : Bool) : AangebrachteVerandering := ⟨60, true, herstelt, false⟩
    art6_275_afwikkeling true ⟨100, 0⟩ [] false none = ⟨⟨100, 0⟩, true, false⟩ ∧
    art6_275_afwikkeling true ⟨100, 0⟩ [] true none = ⟨⟨100, 0⟩, true, true⟩ ∧
    art6_275_afwikkeling true ⟨100, 50⟩ [] true (some o) = ⟨⟨0, 0⟩, false, true⟩ ∧
    art6_275_afwikkeling false ⟨0, 100⟩ [] true none = ⟨⟨0, 100⟩, false, true⟩ ∧
    art6_275_afwikkeling true ⟨100, 0⟩ [keuken true] false none = ⟨⟨40, 0⟩, true, false⟩ ∧
    art6_275_afwikkeling false ⟨0, 100⟩ [keuken true] false none = ⟨⟨0, 40⟩, false, false⟩ ∧
    art6_275_afwikkeling true ⟨60, 50⟩ [keuken true] false none = ⟨⟨0, 50⟩, false, false⟩ ∧
    art6_275_afwikkeling true ⟨100, 0⟩ [keuken false] false none = ⟨⟨100, 0⟩, true, false⟩ ∧
    (let r := ({ kostenNaInroepen := 500 } : Bezitsrekening).metVerrijkingNa 500
     art6_275_afrekening r true = (0, 500) ∧
     art6_275_afwikkeling true (r.vergoedingenVan true none none) [] false none = ⟨⟨0, 500⟩, false, false⟩) := by decide

/-! ## Schadevergoeding naast ontbinding (art. 6:277) -/

/-- Art. 6:277: wie de grond voor ontbinding gaf, vergoedt de schade doordat er wordt ontbonden in plaats van nagekomen. Bij overmacht alleen binnen de grenzen van art. 6:78. -/
@[artikel "6:277" 1, artikel "6:277" 2]
def art6_277_vergoeding (toegerekend : Bool) (waardeBijNakoming waardeNaOntbinding voordeel : Nat)
    (redelijkMaximum : Option Nat := none) (verminderingen : List VerminderingVerrijking := []) : Nat :=
  art6_78_vergoeding toegerekend (waardeBijNakoming - waardeNaOntbinding) voordeel 0 redelijkMaximum verminderingen

/-- **Ontbinden kost de schuldeiser zijn voordeel niet**: met de vergoeding komt hij uit waar hij bij nakoming was geweest. Bij overmacht zonder voordeel voor de ander blijft de schade bij hemzelf. -/
theorem art6_277_alsNagekomen (n o v : Nat) (h : o ≤ n) : o + art6_277_vergoeding true n o v = n ∧ art6_277_vergoeding false n o 0 = 0 := by
  simp [art6_277_vergoeding, art6_78_vergoeding, art6_212_vergoeding]; omega

/-- Art. 6:278: op welke grond de bevoordeelde partij de ongedaanmaking op gang bracht.
Bij ontbinding gaat het om een overeenkomst die al is uitgevoerd. -/
@[artikel "6:278" 1, artikel "6:278" 2]
inductive GrondOngedaanmaking where
  | ontbinding (alUitgevoerd : Bool)
  | andereGrond

/-- Art. 6:278 lid 1 en 2: de bijbetaling die de oorspronkelijke verhouding herstelt.
De bedragen zijn de oorspronkelijke en actuele waarden van wat de partij zou ontvangen
en teruggeven, in die volgorde. Bijbetaling vereist dat de partij aannemelijk alleen door
de gunstige wijziging voor ongedaanmaking koos. Bij positieve referentiewaarden ronden we
naar boven af op hele centen. -/
@[artikel "6:278" 1, artikel "6:278" 2]
def art6_278_bijbetaling (grond : GrondOngedaanmaking) (koosDoorWijziging : Bool)
    (eerstOntvangen eerstTeruggeven nuOntvangen nuTeruggeven : Nat) : Nat :=
  let uitgevoerd := match grond with
    | .ontbinding alUitgevoerd => alUitgevoerd
    | .andereGrond => true
  if uitgevoerd && koosDoorWijziging && decide (0 < eerstOntvangen && 0 < eerstTeruggeven) then
    (eerstTeruggeven * nuOntvangen + (eerstOntvangen - 1)) / eerstOntvangen - nuTeruggeven
  else 0

/-- Een waardestijging die de keuze bepaalde, leidt tot bijbetaling bij ontbinding
én bij ongedaanmaking op andere grond. Bij gelijke waardeverhouding is niets verschuldigd. -/
theorem art6_278_hersteltVerhouding :
    art6_278_bijbetaling (.ontbinding true) true 100 200 150 200 = 100 ∧
    art6_278_bijbetaling (.ontbinding false) true 100 200 150 200 = 0 ∧
    art6_278_bijbetaling (.ontbinding true) false 100 200 150 200 = 0 ∧
    art6_278_bijbetaling .andereGrond true 100 200 150 200 = 100 ∧
    art6_278_bijbetaling .andereGrond true 100 200 150 300 = 0 := by decide

/-- Art. 6:279 lid 2 en 3: de grond om een meerpartijenovereenkomst te ontbinden. -/
@[artikel "6:279" 2, artikel "6:279" 3]
inductive MeerpartijenOntbinding where
  /-- De tekortkoming raakt een bedongen tegenprestatie jegens deze partij zelf. -/
  | individueel (tegenprestatieJegensPartij : Bool)
  /-- De tekortschietende partij heeft samenhangende rechten en verplichtingen. -/
  | gezamenlijk (overigePartijenDoenMee samenhangendeRechtenEnPlichten : Bool)

/-- Art. 6:279: meer dan twee partijen zijn onderling verbonden. Voor zover de aard van
de overeenkomst zich ertegen niet verzet, gelden de gewone eisen voor ontbinding, met
de eigen of gezamenlijke grond uit lid 2 of 3. -/
@[artikel "6:279" 1, artikel "6:279" 2, artikel "6:279" 3]
def Tekortkoming.magMeerpartijenOntbinden (t : Tekortkoming) (d : Dag) (partijen : Nat)
    (aardVerzetZich gerechtvaardigd : Bool) (grond : MeerpartijenOntbinding)
    (tijdelijkOnmogelijk : Bool := false) : Bool :=
  decide (2 < partijen) && !aardVerzetZich && t.magOntbinden d gerechtvaardigd tijdelijkOnmogelijk &&
    match grond with
    | .individueel eigen => eigen
    | .gezamenlijk doenMee samenhang => doenMee && samenhang

/-- Een partij kan zich niet individueel beroepen op de tekortkoming jegens een ander.
Als alle overige partijen gezamenlijk optreden bij samenhangende rechten en verplichtingen,
kunnen zij wel ontbinden zodra art. 6:265 de ontbinding toelaat. -/
theorem art6_279_eigenOfGezamenlijk (t : Tekortkoming) (d : Dag) (h : t.magOntbinden d true = true) :
    t.magMeerpartijenOntbinden d 3 false true (.individueel false) = false ∧
    t.magMeerpartijenOntbinden d 3 false true (.individueel true) = true ∧
    t.magMeerpartijenOntbinden d 3 false true (.gezamenlijk true true) = true ∧
    t.magMeerpartijenOntbinden d 3 false true (.gezamenlijk false true) = false ∧
    t.magMeerpartijenOntbinden d 3 true true (.gezamenlijk true true) = false := by
  simp [Tekortkoming.magMeerpartijenOntbinden, h]

end Wetgeving.BurgerlijkWetboek
