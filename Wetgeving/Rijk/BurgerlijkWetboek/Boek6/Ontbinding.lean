import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.ElektronischeVorm
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Tekortkoming

/-!
# Burgerlijk Wetboek Boek 6: ontbinding van een wederkerige overeenkomst (art. 6:265–6:272, 6:274, 6:276 en 6:277)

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

/-- Art. 6:274: de eerste dag waarop de ontvanger met de teruggave in verzuim is. Nam hij de prestatie te kwader trouw aan terwijl ontbinding dreigde, dan vanaf de ontvangst; anders volgens de gewone regels (`gewoon`). -/
@[artikel "6:274"]
def art6_274_verzuimVanaf (dreigdeOntbinding teKwaderTrouw : Bool) (ontvangen : Dag) (gewoon : Option Dag) : Option Dag := if dreigdeOntbinding && teKwaderTrouw then some ontvangen else gewoon

/-- **Wie nog snel een aanbetaling int terwijl hij weet dat het misgaat, betaalt rente vanaf die dag**; wie te goeder trouw is, pas na een ingebrekestelling. -/
theorem art6_274_aanbetaling (o : Dag) (g : Option Dag) : art6_274_verzuimVanaf true true o g = some o ∧ art6_274_verzuimVanaf true false o g = g ∧ art6_274_verzuimVanaf false true o g = g := ⟨rfl, rfl, rfl⟩

/-! ## Schadevergoeding naast ontbinding (art. 6:277) -/

/-- Art. 6:277: wie de grond voor ontbinding gaf, vergoedt de schade doordat er wordt ontbonden in plaats van nagekomen. Bij overmacht alleen binnen de grenzen van art. 6:78. -/
@[artikel "6:277" 1, artikel "6:277" 2]
def art6_277_vergoeding (toegerekend : Bool) (waardeBijNakoming waardeNaOntbinding voordeel : Nat) : Nat := art6_78_vergoeding toegerekend (waardeBijNakoming - waardeNaOntbinding) voordeel

/-- **Ontbinden kost de schuldeiser zijn voordeel niet**: met de vergoeding komt hij uit waar hij bij nakoming was geweest. Bij overmacht zonder voordeel voor de ander blijft de schade bij hemzelf. -/
theorem art6_277_alsNagekomen (n o v : Nat) (h : o ≤ n) : o + art6_277_vergoeding true n o v = n ∧ art6_277_vergoeding false n o 0 = 0 := by
  simp [art6_277_vergoeding, art6_78_vergoeding]; omega

end Wetgeving.BurgerlijkWetboek
