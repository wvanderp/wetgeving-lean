import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Bezit
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.ElektronischeVorm
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OnrechtmatigeDaadGevolgen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Tekortkoming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.WettelijkeRente

/-!
# Burgerlijk Wetboek Boek 6: ontbinding van een wederkerige overeenkomst (art. 6:265–6:279)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

Bedragen in centen. Of een tekortkoming de ontbinding rechtvaardigt, is een open norm en dus invoer. De termijnen staan in `Boek3/Verjaring.lean` (art. 3:311).
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Het recht om te ontbinden (art. 6:265 en 6:266) -/

/-- Nakomen kan nu niet, maar later wel, zoals bij een staking of een overstroming. Is er inmiddels nagekomen, dan: het kon tot die tijd niet. Is het beletsel voorbij en is er nog niet nagekomen, dan geldt dit niet meer en is er weer verzuim nodig. -/
@[artikel "6:265" 2, artikel "6:266" 2]
structure TijdelijkeOnmogelijkheid where
  sinds : Dag
  /-- Art. 6:266 lid 2: door schuld van de schuldenaar of zijn ondergeschikte schoot de zorg tekort die van hem mocht worden gevergd. -/
  zorgTekort : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:265 en 6:266: kan de wederpartij op dag `d` ontbinden? `gerechtvaardigd`: de tekortkoming is, gezien haar bijzondere aard of geringe betekenis, zwaar genoeg.
Schuld is niet nodig. Kan de schuldenaar nog nakomen, dan moet hij eerst in verzuim zijn (lid 2) of moet het tekort al vaststaan (art. 6:80). Een prestatie die voor een deel onmogelijk is, splitst `Tekortkoming.ontbindbareDelen`.

Schuldeisersverzuim (art. 6:266). Werd nakomen "tijdens het verzuim van de schuldeiser" onmogelijk, blijvend of tijdelijk, dan kan hij alleen ontbinden als de schuldenaar slecht voor de prestatie zorgde (lid 2). Beslissend is de dag waarop zij onmogelijk werd, net als bij art. 6:64: dat de schuldeiser
daarna weer meewerkt, verandert dat niet. Andere lezing: lid 1 zegt "in verzuim is", dus het verbod vervalt als zijn verzuim voorbij is; dan kreeg hij zijn prijs terug door zich te melden nadat de zaak verloren ging. Werd nakomen buiten dat verzuim onmogelijk, dan is hij
"ten aanzien" van die prestatie niet in verzuim en geldt lid 1 niet. Een tijdelijk beletsel telt vanaf de opeisbaarheid, of eerder als de gevolgen van art. 6:80 al zijn ingetreden. Zolang een beletsel duurt dat zonder zorgtekort tijdens het verzuim van de schuldeiser ontstond, beslist het ook als de schuldenaar intussen in verzuim raakt: de schuldeiser kan dan niet ontbinden, maar wel schadevergoeding vorderen als het tekort is toe te rekenen (`Tekortkoming.schadeplichtig`). Kan nakomen nog, dan kan hij niet ontbinden zolang hij zelf in verzuim is.

Te laat nagekomen. Leeskeuze: het recht blijft. "Iedere tekortkoming" geeft de bevoegdheid (lid 1), ook te laat komen; lid 2 zegt wanneer zij "ontstaat", niet dat nakoming haar weer wegneemt. Of de vertraging dan nog zwaar genoeg is, is `gerechtvaardigd`.
Andere lezing: lid 2 vraagt dat de schuldenaar op de dag van ontbinden "in verzuim is", dus na nakoming kan het niet meer. De toestand op de dag van nakoming beslist, en een verzuim dat die dag begon, telt mee. Nakomen op of voor de dag van opeisbaarheid is geen tekortkoming. -/
@[artikel "6:265" 1, artikel "6:265" 2, artikel "6:266" 1, artikel "6:266" 2]
def Tekortkoming.magOntbinden (t : Tekortkoming) (d : Dag) (gerechtvaardigd : Bool) (tijdelijk : Option TijdelijkeOnmogelijkheid := none) : Bool :=
  let peil : Dag := t.nagekomen.elim d (min d)
  let onvervuld : Tekortkoming := { t with nagekomen := none, onmogelijk := none }
  gerechtvaardigd && (t.openstaand d || t.nagekomen.any (t.opeisbaar < ·)) &&
    match t.onmogelijk.filter fun o => decide (o.sinds ≤ d) && t.nagekomen.all (o.sinds < ·) with
    | some o => !t.schuldeiser.any (·.op o.sinds) || o.zorgTekort
    | none => match tijdelijk.filter fun w => decide (w.sinds ≤ d) && t.nagekomen.all (w.sinds < ·) with
      | some w => (!t.schuldeiser.any (·.op w.sinds) || w.zorgTekort) && (decide (t.opeisbaar ≤ peil) || onvervuld.vervroegd peil)
      | none => onvervuld.inVerzuim peil || onvervuld.vervroegd peil

/-- Is er op dag `d` nog niet nagekomen, dan beslist de toestand op die dag zelf: blijvend of tijdelijk onmogelijk, verzuim of vervroeging, met art. 6:266 voor onmogelijkheid die tijdens verzuim van de schuldeiser ontstond. -/
theorem Tekortkoming.magOntbinden_openstaand (t : Tekortkoming) (d : Dag) (g : Bool) (k : Option TijdelijkeOnmogelijkheid) (h : t.openstaand d = true) : t.magOntbinden d g k = (g &&
    match t.onmogelijk.filter (·.sinds ≤ d) with
    | some o => !t.schuldeiser.any (·.op o.sinds) || o.zorgTekort
    | none => match k.filter (·.sinds ≤ d) with
      | some w => (!t.schuldeiser.any (·.op w.sinds) || w.zorgTekort) && (decide (t.opeisbaar ≤ d) || t.vervroegd d)
      | none => t.inVerzuim d || t.vervroegd d) := by
  have hi (hf : t.onmogelijk.filter (·.sinds ≤ d) = none) : t.isOnmogelijk d = false := by
    unfold isOnmogelijk
    cases ho : t.onmogelijk with
    | none => rfl
    | some o => simp_all [Option.filter]
  have hv : ({ t with nagekomen := none, onmogelijk := none } : Tekortkoming).inVerzuim d = t.verzuimLoopt d := by simp [inVerzuim, verzuimLoopt, isOnmogelijk, begin_, h, show ({ t with nagekomen := none, onmogelijk := none } : Tekortkoming).openstaand d = true from rfl]
  have hw : ({ t with nagekomen := none, onmogelijk := none } : Tekortkoming).vervroegd d = t.vervroegd d := by simp [vervroegd, h, show ({ t with nagekomen := none, onmogelijk := none } : Tekortkoming).openstaand d = true from rfl]
  have hr (hf : t.onmogelijk.filter (·.sinds ≤ d) = none) : t.verzuimLoopt d = t.inVerzuim d := by simp [inVerzuim, hi hf]
  cases hn : t.nagekomen with
  | none =>
    simp only [magOntbinden, h, hn, Option.elim_none, Option.all_none, hv, hw, Bool.true_or, Bool.and_true]
    cases hc : t.onmogelijk.filter (·.sinds ≤ d) with
    | some _ => rfl
    | none => simp only [hr hc]
  | some n =>
    have hd : d < n := by simpa [openstaand, hn] using h
    have hm : min d n = d := Nat.min_eq_left (Nat.le_of_lt hd)
    have hf : (fun o : Onmogelijkheid => decide (o.sinds ≤ d) && decide (o.sinds < n)) = fun o => decide (o.sinds ≤ d) := by
      funext o
      by_cases ho : o.sinds ≤ d
      · simp [ho, Nat.lt_of_le_of_lt ho hd]
      · simp [ho]
    have hf' : (fun w : TijdelijkeOnmogelijkheid => decide (w.sinds ≤ d) && decide (w.sinds < n)) = fun w => decide (w.sinds ≤ d) := by
      funext w
      by_cases ho : w.sinds ≤ d
      · simp [ho, Nat.lt_of_le_of_lt ho hd]
      · simp [ho]
    simp only [magOntbinden, h, hn, Option.elim_some, Option.all_some, hm, hf, hf', hv, hw, Bool.true_or, Bool.and_true]
    cases hc : t.onmogelijk.filter (·.sinds ≤ d) with
    | some _ => rfl
    | none => simp only [hr hc]

/-- **Overmacht beschermt tegen schadevergoeding, niet tegen ontbinding.** Verbrandt de gehuurde feestzaal buiten ieders schuld, dan kan de huurder van de overeenkomst af, maar krijgt hij geen schadevergoeding. -/
theorem art6_265_overmacht (o : Dag) : let t : Tekortkoming := { opeisbaar := o, onmogelijk := some { sinds := o } }
    t.magOntbinden o true = true ∧ t.schadeplichtig o = false := by
  simp [Tekortkoming.magOntbinden, Tekortkoming.schadeplichtig, Tekortkoming.openstaand, Tekortkoming.onmogelijkheidToegerekend, Tekortkoming.verzuimLoopt, Oorzaak.toerekenbaar, Option.filter]

/-- **Zonder ingebrekestelling meestal geen ontbinding.** Kan de ander nog nakomen en is er geen verzuim, dan is ontbinden te vroeg, hoe ernstig het ook is. -/
theorem art6_265_lid2_teVroeg (t : Tekortkoming) (d : Dag) (g : Bool) (hn : t.openstaand d = true) (hv : t.inVerzuim d = false) (ho : t.onmogelijk = none) (hw : t.vervroeging = none) : t.magOntbinden d g = false := by
  simp [t.magOntbinden_openstaand d g none hn, Tekortkoming.vervroegd, hv, ho, hw]

/-- **Een gat in de wet: vertraging buiten schuld, terwijl nakomen wel kan.** Voor verzuim is toerekening nodig (art. 6:81) en voor ontbinding is dan verzuim nodig (art. 6:265 lid 2). Letterlijk kan de schuldeiser dan niet ontbinden en krijgt hij geen schadevergoeding, hoe lang het ook duurt en
hoe vaak hij ook aanmaant. Zijn eigen prestatie opschorten kan wel zodra de ander te laat is, dus vanaf de dag na de leverdag, want art. 6:262 vraagt geen toerekening. -/
theorem art6_265_vertragingBuitenSchuld (t : Tekortkoming) (d : Dag) (g : Bool) (h : t.oorzaak.toerekenbaar = false) (ho : t.onmogelijk = none) (hw : t.vervroeging = none) :
    t.magOntbinden d g = false ∧ t.schadeplichtig d = false ∧ (Opschortingsgrond.nietNagekomen (decide (t.opeisbaar < d) && t.openstaand d) false false).magOpschorten {} = (decide (t.opeisbaar < d) && t.openstaand d) :=
  ⟨by simp [Tekortkoming.magOntbinden, Tekortkoming.inVerzuim, Tekortkoming.verzuimLoopt, Tekortkoming.vervroegd, h, ho, hw], t.art6_74_overmacht d h ho,
    by simp [Opschortingsgrond.magOpschorten, Opschortingsbeletsel.belet]⟩

/-- **Kan de ander tijdelijk niet nakomen, dan is ontbinden mogelijk zonder ingebrekestelling en zonder schuld, maar pas vanaf de leverdatum.** Een te kleine tekortkoming rechtvaardigt het nooit. -/
theorem art6_265_tijdelijk (o d : Dag) (t : Tekortkoming) (k : Option TijdelijkeOnmogelijkheid) : let staking : Tekortkoming := { opeisbaar := o }
    (staking.magOntbinden d true (some { sinds := o }) = true ↔ o ≤ d) ∧ staking.magOntbinden d true = false ∧ t.magOntbinden d false k = false := by
  refine ⟨?_, by simp [Tekortkoming.magOntbinden, Tekortkoming.inVerzuim, Tekortkoming.verzuimLoopt, Tekortkoming.vervroegd], by simp [Tekortkoming.magOntbinden]⟩
  by_cases h : o ≤ d <;> simp [Tekortkoming.magOntbinden, Tekortkoming.openstaand, Tekortkoming.inVerzuim, Tekortkoming.verzuimLoopt, Tekortkoming.vervroegd, Option.filter, h]

/-- **Een staking die al voor de leverdag begint, geeft pas op de leverdag het recht om te ontbinden**, tenzij al vaststaat dat het te laat wordt (art. 6:80). Begint zij later, dan vanaf die dag. -/
theorem art6_265_tijdelijkVooraf : let t : Tekortkoming := { opeisbaar := 50 }
    [20, 49, 50].map (t.magOntbinden · true (some { sinds := 20 })) = [false, false, true] ∧ [59, 60].map (t.magOntbinden · true (some { sinds := 60 })) = [false, true] ∧
    [19, 20].map (({ t with vervroeging := some (.vaststaand 20) } : Tekortkoming).magOntbinden · true (some { sinds := 20 })) = [false, true] := by decide

/-- **De bruidstaart die vijf dagen na de bruiloft komt, hoeft het bruidspaar niet meer te betalen**, ook als hij al is bezorgd (art. 6:265 lid 1). Eén dag te laat is al te laat; of dat zwaar genoeg weegt, is `gerechtvaardigd`. Wie op tijd nakomt, of binnen de termijn van de aanmaning,
geeft geen recht om te ontbinden, ook niet als eerder vaststond dat hij te laat zou zijn. -/
theorem art6_265_lid1_teLaat : let t (geleverd : Dag) : Tekortkoming := { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.termijn 10], nagekomen := some geleverd }
    [10, 11, 14, 15, 40].map ((t 15).magOntbinden · true) = [false, true, true, true, true] ∧ (t 15).magOntbinden 15 false = false ∧ [10, 11, 12].map ((t 11).magOntbinden · true) = [false, true, true] ∧
    [9, 10, 11].map ((t 10).magOntbinden · true) = [false, false, false] ∧ ({ t 15 with oorzaak := {} } : Tekortkoming).magOntbinden 20 true = false ∧
    [18, 21, 40].map (({ t 18 with gronden := [.ingebrekestelling (.aanmaning .schriftelijk ⟨some 12, 12, false, none⟩ 20 true)] } : Tekortkoming).magOntbinden · true) = [false, false, false] ∧
    [4, 5, 9, 10, 20].map (({ t 10 with gronden := [], vervroeging := some (.vaststaand 5) } : Tekortkoming).magOntbinden · true) = [false, true, true, false, false] ∧
    [4, 5, 15, 20].map (({ t 15 with gronden := [], vervroeging := some (.vaststaand 5) } : Tekortkoming).magOntbinden · true) = [false, true, true, true] := by decide

/-- **Wat na de levering gebeurt, geeft geen recht om te ontbinden**: gaat een geleverde zaak daarna teniet, dan is dat geen tekortkoming. Kwam zij te laat, dan blijft het recht dat daardoor al bestond, ook als zij nog op de leverdag tenietgaat. Was nakomen tot de late levering tijdelijk onmogelijk, dan blijft het recht dat zo ontstond.
Nam de koper de prestatie zelf eerst niet af, dan is het verzuim van de verkoper daardoor geëindigd (art. 6:61 lid 1), en geeft de latere levering geen recht om te ontbinden. -/
theorem art6_265_naLevering : let t : Tekortkoming := { opeisbaar := 10, nagekomen := some 15 }
    [15, 16].map (fun b => ({ t with onmogelijk := some { sinds := b } } : Tekortkoming).magOntbinden 20 true) = [false, false] ∧ ({ t with onmogelijk := some { sinds := 14 } } : Tekortkoming).magOntbinden 20 true = true ∧
    [15, 16].map (fun b => ({ t with oorzaak := { schuld := true }, gronden := [.termijn 10], onmogelijk := some { sinds := b } } : Tekortkoming).magOntbinden 20 true) = [true, true] ∧
    [14, 15].map (fun b => t.magOntbinden 20 true (some { sinds := b })) = [true, false] ∧ ({ t with nagekomen := some 10 } : Tekortkoming).magOntbinden 20 true (some { sinds := 8 }) = false ∧
    [11, 12, 20, 21, 30].map (({ t with oorzaak := { schuld := true }, gronden := [.termijn 10], nagekomen := some 21, schuldeiser := some { grond := .verhindering true true, van := 12, totEnMet := some 20 } } : Tekortkoming).magOntbinden · true) =
      [true, false, false, false, false] := by decide

/-- **Wie zelf in verzuim is, kan niet ontbinden**, tenzij de prestatie buiten zijn verzuim al (tijdelijk) onmogelijk werd, of tijdens zijn verzuim doordat de ander er slecht op paste. -/
theorem art6_266_eigenVerzuim (t : Tekortkoming) (s : Schuldeisersverzuim) (d : Dag) (g : Bool) (k : Option TijdelijkeOnmogelijkheid) (hs : t.schuldeiser = some s) (hn : t.openstaand d = true) (h : s.op d = true)
    (hz : t.onmogelijk.all (fun o => s.op o.sinds && !o.zorgTekort) = true) (hk : k.all (fun w => s.op w.sinds && !w.zorgTekort) = true) : t.magOntbinden d g k = false := by
  have hv : t.inVerzuim d = false := t.art6_61_geenVerzuim s d hs h
  have hw : t.vervroegd d = false := by simp [Tekortkoming.vervroegd, hs, art6_61_nooitBeide s (min t.opeisbaar d) d h (Nat.min_le_right _ _)]
  have ht (hf : t.onmogelijk.filter (·.sinds ≤ d) = none) : t.magOntbinden d g k = false := by
    rw [t.magOntbinden_openstaand d g k hn, hf]
    cases hc : k with
    | none => simp [hv, hw]
    | some w =>
      simp only [hc, Option.all_some, Bool.and_eq_true, Bool.not_eq_true'] at hk
      by_cases hd : w.sinds ≤ d <;> simp [Option.filter, hd, hs, hk.1, hk.2, hv, hw]
  cases ho : t.onmogelijk with
  | none => exact ht (by simp [ho])
  | some o =>
    by_cases hd : o.sinds ≤ d
    · simp only [ho, Option.all_some, Bool.and_eq_true, Bool.not_eq_true'] at hz
      simp [t.magOntbinden_openstaand d g k hn, ho, Option.filter, hd, hs, hz.1, hz.2]
    · exact ht (by simp [ho, Option.filter, hd])

/-- **Ging het paard dood terwijl de koper het niet ophaalde, dan krijgt hij zijn prijs ook niet terug door zich daarna te melden** (art. 6:266 lid 2). Vanaf de dag waarop nakomen tijdens het schuldeisersverzuim onmogelijk werd, beslist alleen of de verkoper slecht voor de prestatie zorgde.
Dat is dezelfde maatstaf als voor de toerekening in art. 6:64. -/
theorem art6_266_lid2_naVerzuim (t : Tekortkoming) (s : Schuldeisersverzuim) (o : Onmogelijkheid) (d : Dag) (k : Option TijdelijkeOnmogelijkheid) (hs : t.schuldeiser = some s) (ho : t.onmogelijk = some o)
    (hn : t.openstaand d = true) (h : s.op o.sinds = true) (hd : o.sinds ≤ d) : t.magOntbinden d true k = o.zorgTekort ∧ t.magOntbinden d true k = t.onmogelijkheidToegerekend o := by
  have : t.magOntbinden d true k = o.zorgTekort := by simp [t.magOntbinden_openstaand d true k hn, ho, Option.filter, hd, hs, h]
  exact ⟨this, by rw [this, t.art6_64_nietOpgehaald o s hs h]⟩

/-- **Alleen wat tijdens het schuldeisersverzuim misging, is voor de schuldeiser.** Hij was van dag 11 tot en met 30 in verzuim. Stierf het paard op dag 20, dan kan hij nooit ontbinden, ook niet op dag 31; stierf het op dag 5 of pas op dag 35, dan vanaf die dag wel. -/
theorem art6_266_dagVanOnmogelijkheid : let t (dood : Dag) : Tekortkoming := { opeisbaar := 10, schuldeiser := some { grond := .verhindering true true, van := 11, totEnMet := some 30 }, onmogelijk := some { sinds := dood } }
    [20, 30, 31, 90].map ((t 20).magOntbinden · true) = [false, false, false, false] ∧ [4, 5, 12, 31].map ((t 5).magOntbinden · true) = [false, true, true, true] ∧ [30, 34, 35].map ((t 35).magOntbinden · true) = [false, false, true] := by decide

/-- De uitzondering van art. 6:266 lid 2 bestaat echt: de koper haalt zijn paard niet op, en de verkoper laat het verhongeren. -/
theorem art6_266_lid2_paard : let t (zorg : Bool) : Tekortkoming :=
      { opeisbaar := 10, schuldeiser := some { grond := .verhindering true true, van := 11 }, onmogelijk := some { sinds := 20, zorgTekort := zorg } }
    (t true).magOntbinden 20 true = true ∧ (t true).schadeplichtig 20 = true ∧ (t false).magOntbinden 20 true = false ∧ (t false).schadeplichtig 20 = false := by decide

/-- Een aantal delen van de prestatie, zoals stoelen of maanden, waarin de schuldenaar tekortschiet, met wat er voor die delen geldt. -/
@[artikel "6:265" 1, artikel "6:265" 2]
structure Ontbindingsdeel where
  aantal : Nat
  /-- Deze delen zijn blijvend onmogelijk geworden. -/
  onmogelijk : Option Onmogelijkheid := none
  /-- Deze delen kunnen nu niet, later wel. -/
  tijdelijk : Option TijdelijkeOnmogelijkheid := none
  deriving DecidableEq, Repr

/-- Art. 6:265 lid 1 en 2 en 6:266: voor hoeveel delen kan de wederpartij op dag `d` ontbinden? "Voor zover" nakoming niet onmogelijk is, is verzuim nodig; dat wordt per deel in `delen` bekeken. Het verzuim van de schuldeiser geldt voor de hele prestatie; per deel verschilt alleen op welke dag het onmogelijk werd.
"Geheel of gedeeltelijk": `goedNagekomen` delen zijn behoorlijk geleverd. Die vallen alleen mee weg als het tekort ook ontbinding van het geheel rechtvaardigt (`geheelGerechtvaardigd`, lid 1) en de wederpartij voor alle andere delen kan ontbinden.
Leeskeuze: is een deel onmogelijk en kan de rest nog, dan geeft dat deel alleen geen recht om de rest of het geheel te ontbinden. Andere lezing: ook een gedeeltelijke onmogelijkheid kan ontbinding van het geheel rechtvaardigen (lid 1). De uitkomst is het aantal delen `weg` van `Ruil.prijsNa` en `Ruil.ongedaan` (`art6_270_ontbindbareDelen`). -/
@[artikel "6:265" 1, artikel "6:265" 2, artikel "6:266" 1, artikel "6:266" 2]
def Tekortkoming.ontbindbareDelen (t : Tekortkoming) (d : Dag) (gerechtvaardigd : Bool) (delen : List Ontbindingsdeel) (goedNagekomen : Nat := 0) (geheelGerechtvaardigd : Bool := false) : Nat :=
  let kan (deel : Ontbindingsdeel) : Bool := ({ t with onmogelijk := deel.onmogelijk } : Tekortkoming).magOntbinden d gerechtvaardigd deel.tijdelijk
  ((delen.filter kan).map (·.aantal)).sum + (if geheelGerechtvaardigd && !delen.isEmpty && delen.all kan then goedNagekomen else 0)

/-- **Komen er maar vier van de zes stoelen, dan kan de koper ontbinden voor de twee die ontbreken, of voor alle zes als het tekort dat rechtvaardigt** (art. 6:265 lid 1: "geheel of gedeeltelijk"). Kan een van die twee nog worden geleverd zonder dat er verzuim is, dan alleen voor de andere.
Is alles goed geleverd, dan valt er niets te ontbinden. -/
theorem art6_265_lid1_geheel : let t : Tekortkoming := { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.termijn 10] }
    [10, 11].map (t.ontbindbareDelen · true [{ aantal := 2 }] 4 true) = [0, 6] ∧ t.ontbindbareDelen 11 true [{ aantal := 2 }] 4 false = 2 ∧ t.ontbindbareDelen 11 true [] 6 true = 0 ∧
    ({ opeisbaar := 10 } : Tekortkoming).ontbindbareDelen 12 true [{ aantal := 1, onmogelijk := some { sinds := 12 } }, { aantal := 1 }] 4 true = 1 := by decide

/-- **Verbranden er tien van de honderd stoelen, dan kan de koper meteen voor die tien ontbinden, en voor de andere negentig pas na een aanmaning** (art. 6:265 lid 2). Hetzelfde geldt als er tien tijdelijk niet geleverd kunnen worden.
Gingen er dertig verloren voordat de koper de rest niet afnam, dan kan hij voor die dertig ontbinden en voor de rest niet (art. 6:266 lid 1). -/
theorem art6_265_lid2_voorZover : let t : Tekortkoming := { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.ingebrekestelling (.aanmaning .schriftelijk ⟨some 12, 12, false, none⟩ 20 true)] }
    let brand : List Ontbindingsdeel := [{ aantal := 10, onmogelijk := some { sinds := 12 } }, { aantal := 90 }]; let staking : List Ontbindingsdeel := [{ aantal := 10, tijdelijk := some { sinds := 8 } }, { aantal := 90 }]
    [11, 12, 20, 21].map (t.ontbindbareDelen · true brand) = [0, 10, 10, 100] ∧ [9, 10, 21].map (t.ontbindbareDelen · true staking) = [0, 10, 100] ∧ t.ontbindbareDelen 21 false brand = 0 ∧
    ({ opeisbaar := 10, schuldeiser := some { grond := .verhindering true true, van := 11 } } : Tekortkoming).ontbindbareDelen 12 true [{ aantal := 30, onmogelijk := some { sinds := 5 } }, { aantal := 70 }] = 30 := by decide

/-- **Ook bij een tijdelijk beletsel beslist de dag waarop het ontstond** (art. 6:266 lid 2: "onmogelijk", niet alleen blijvend). De koper haalt van dag 11 tot en met 30 niet op en op dag 20 maakt een overstroming levering een tijd onmogelijk. Zolang dat duurt, kan hij niet ontbinden,
ook niet als hij zich op dag 31 meldt; wel als de verkoper slecht voor de zaak zorgde, en dan ook tijdens zijn eigen verzuim. Een beletsel van daarvoor of daarna geeft het recht wel. -/
theorem art6_266_lid2_tijdelijk : let t : Tekortkoming := { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.termijn 34], schuldeiser := some { grond := .verhindering true true, van := 11, totEnMet := some 30 } }
    let kan (sinds : Dag) (zorg : Bool) (d : Dag) := t.magOntbinden d true (some { sinds := sinds, zorgTekort := zorg })
    [20, 30, 31, 40].map (kan 20 false) = [false, false, false, false] ∧ [19, 20, 31].map (kan 20 true) = [false, true, true] ∧ [9, 10, 12].map (kan 10 false) = [false, true, true] ∧ [30, 31, 32].map (kan 31 false) = [false, true, true] ∧
    [34, 35].map (t.magOntbinden · true) = [false, true] ∧ ({ t with opeisbaar := 40 } : Tekortkoming).magOntbinden 25 true (some { sinds := 20, zorgTekort := true }) = false ∧
    [false, true].map (fun zorg => t.ontbindbareDelen 31 true [{ aantal := 3, tijdelijk := some { sinds := 20, zorgTekort := zorg } }, { aantal := 7 }]) = [0, 3] := by decide

/-- **Slechte zorg van de verkoper neemt het recht om te ontbinden niet weg** (art. 6:266 lid 2 met 6:80 lid 1). Levering op dag 40; op dag 10 staat vast dat het te laat wordt, en van dag 11 tot en met 15 werkt de koper niet mee. Ontstaat op dag 14 een tijdelijk beletsel door slechte zorg,
dan kan de koper vanaf dag 16 ontbinden, net als zonder dat beletsel. Ligt het niet aan de zorg, dan niet. -/
theorem art6_266_lid2_vervroegd : let t : Tekortkoming := { opeisbaar := 40, vervroeging := some (.vaststaand 10), schuldeiser := some { grond := .verhindering true true, van := 11, totEnMet := some 15 } }
    let beletsel (zorg : Bool) : TijdelijkeOnmogelijkheid := { sinds := 14, zorgTekort := zorg }
    [14, 15, 16, 20].map (t.magOntbinden · true (some (beletsel true))) = [false, false, true, true] ∧ [14, 15, 16, 20].map (t.magOntbinden · true) = [false, false, true, true] ∧
    [16, 20, 40].map (t.magOntbinden · true (some (beletsel false))) = [false, false, false] ∧ ({ t with vervroeging := none } : Tekortkoming).magOntbinden 20 true (some (beletsel true)) = false ∧
    [false, true].map (fun zorg => t.ontbindbareDelen 20 true [{ aantal := 3, tijdelijk := some (beletsel zorg) }]) = [0, 3] := by decide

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

/-- Art. 6:268 met art. 3:311 lid 1: de laatste dag waarop de rechtsvordering tot ontbinding niet is verjaard. `bekend`: de dag waarop de schuldeiser de tekortkoming kende. Stuiting en verlenging tellen mee (art. 3:316–3:321).
Dit is geen vordering tot nakoming: een aanmaning stuit alleen als er binnen zes maanden een daad als een eis op volgt (art. 3:317 lid 2). -/
@[artikel "6:268"]
def art6_268_laatsteDag (bekend : Option Dag) (tekortkoming : Dag) (handelingen : List (Dag × Stuitingshandeling) := []) (verlengingen : List Verlenging := []) : Option Dag :=
  let vordering := Vordering.ontbindingOfHerstel bekend tekortkoming
  vordering.laatsteDag.bind fun einde => verjaringMet einde vordering.duur (stuitingenVan false handelingen) verlengingen

/-- Art. 6:268, eerste zin: kan op dag `d` nog buiten de rechter om worden ontbonden, gelet op de verjaring? Is de rechtsvordering verjaard, dan vervalt die bevoegdheid, ook als niemand zich op verjaring beroept.
Tweede zin: ter afwering van een rechtsvordering of andere rechtsmaatregel uit de overeenkomst kan het altijd. -/
@[artikel "6:268"]
def art6_268_nogMogelijk (bekend : Option Dag) (tekortkoming d : Dag) (alsVerweer : Bool) (handelingen : List (Dag × Stuitingshandeling) := []) (verlengingen : List Verlenging := []) : Bool :=
  alsVerweer || !isVerjaard (art6_268_laatsteDag bekend tekortkoming handelingen verlengingen) d

/-- Art. 6:268, tweede zin, met art. 3:322 lid 1: staat de verjaring niet in de weg aan ontbinding door de rechter, gevorderd op dag `d`? De rechter past verjaring alleen toe als de wederpartij zich erop beroept, en nooit als de ontbinding dient ter afwering. -/
@[artikel "6:268"]
def art6_268_rechterKanNog (bekend : Option Dag) (tekortkoming d : Dag) (alsVerweer beroepOpVerjaring : Bool) (handelingen : List (Dag × Stuitingshandeling) := []) (verlengingen : List Verlenging := []) : Bool :=
  alsVerweer || !art3_322_afgewezen (isVerjaard (art6_268_laatsteDag bekend tekortkoming handelingen verlengingen) d) beroepOpVerjaring none d

/-- **Na vijf jaar kun je niet meer ontbinden om je geld terug te krijgen, wel om niet te hoeven betalen.** Bekend op 1 maart 2021. -/
theorem art6_268_vijfJaar : let b := Datum.nr ⟨2021, 3, 1⟩
    art6_268_nogMogelijk (some b) b (Datum.nr ⟨2026, 3, 1⟩) false = true ∧ art6_268_nogMogelijk (some b) b (Datum.nr ⟨2026, 3, 2⟩) false = false ∧
    art6_268_nogMogelijk (some b) b (Datum.nr ⟨2026, 3, 2⟩) true = true := by decide +kernel

/-- **Een brief met een voorbehoud redt het recht om te ontbinden niet, een erkenning door de wederpartij wel** (art. 3:317 lid 2 en 3:318). Bekend op 1 maart 2021, erkend op 1 februari 2026: ontbinden kan tot en met 1 februari 2031. Een aanmaning helpt als er op tijd een eis op volgt.
Loopt er een verlenging, zoals tussen echtgenoten, dan is de termijn nog niet om. -/
theorem art6_268_stuiting : let b := Datum.nr ⟨2021, 3, 1⟩; let brief := Datum.nr ⟨2026, 2, 1⟩; let kan (d : Datum) (h : List (Dag × Stuitingshandeling)) := art6_268_nogMogelijk (some b) b d.nr false h
    kan ⟨2026, 3, 2⟩ [(brief, .voorbehoud true true)] = false ∧ kan ⟨2026, 3, 2⟩ [(brief, .aanmaning true none)] = false ∧ kan ⟨2031, 2, 1⟩ [(brief, .erkenning)] = true ∧ kan ⟨2031, 2, 2⟩ [(brief, .erkenning)] = false ∧
    kan ⟨2026, 3, 2⟩ [(brief, .aanmaning true (some (Datum.nr ⟨2026, 5, 1⟩, .eis .toegewezen)))] = true ∧
    art6_268_nogMogelijk (some b) b (Datum.nr ⟨2026, 3, 2⟩) false [] [{ grond := .echtgenotenOfPartners, van := b }] = true := by decide +kernel

/-- **De rechter kan ook na vijf jaar nog ontbinden, als niemand over de verjaring begint of als het een verweer is**; een brief helpt dan alleen nog als verweer (art. 6:268 en 3:322 lid 1). -/
theorem art6_268_rechter : let b := Datum.nr ⟨2021, 3, 1⟩; let kan (d : Datum) (verweer beroep : Bool) := art6_268_rechterKanNog (some b) b d.nr verweer beroep
    kan ⟨2026, 3, 1⟩ false true = true ∧ kan ⟨2026, 3, 2⟩ false true = false ∧ kan ⟨2026, 3, 2⟩ false false = true ∧ kan ⟨2026, 3, 2⟩ true true = true ∧
    art6_268_nogMogelijk (some b) b (Datum.nr ⟨2026, 3, 2⟩) false = false ∧ art6_268_rechterKanNog (some b) b (Datum.nr ⟨2026, 3, 2⟩) false true [(Datum.nr ⟨2026, 2, 1⟩, .erkenning)] = true ∧
    art6_268_rechterKanNog (some b) b (Datum.nr ⟨2026, 3, 2⟩) false true [] [{ grond := .echtgenotenOfPartners, van := b }] = true := by decide +kernel

/-! ## De gevolgen (art. 6:269–6:272, 6:274 en 6:276) -/

/-- Art. 6:269: werkt een aanbod om alsnog na te komen? Niet meer als het kwam nadat de ontbinding was gevorderd, en de rechter die uitspreekt. Verder werkt ontbinding niet terug (`Ontbindingswijze.verbintenisGeldt`). -/
@[artikel "6:269"]
def art6_269_aanbodWerkt (aanbod gevorderd : Dag) (uitgesproken : Bool) : Bool := !(uitgesproken && decide (gevorderd < aanbod))

/-- **Alsnog leveren tijdens de rechtszaak redt de overeenkomst niet**, als de rechter de ontbinding uitspreekt. Leeskeuze: een aanbod op de dag van de vordering zelf is nog op tijd. -/
theorem art6_269_tijdensProces (v : Dag) : art6_269_aanbodWerkt (v + 1) v true = false ∧ art6_269_aanbodWerkt (v + 1) v false = true ∧ art6_269_aanbodWerkt v v true = true := by simp [art6_269_aanbodWerkt]

/-- Art. 6:269 en 6:271: golden de verbintenissen die de ontbinding treft, op dag `d` nog? De ontbinding "heeft geen terugwerkende kracht" en "bevrijdt" pas vanaf dan. Wat ervoor is betaald of geleverd, had dus een rechtsgrond en is niet onverschuldigd betaald (art. 6:203); het moet
terug op grond van art. 6:271. Wie daarna nog presteert, doet dat zonder rechtsgrond. Leeskeuze: op de dag van de ontbinding zelf gelden zij nog. -/
@[artikel "6:269", artikel "6:271"]
def Ontbindingswijze.verbintenisGeldt (o : Ontbindingswijze) (d : Dag) : Bool := o.op.all (d ≤ ·)

/-- **Wie na de ontbindingsbrief nog een termijn betaalt, betaalt zonder rechtsgrond; wat hij ervoor betaalde, had die wel** (art. 6:269 en 6:271). Een telefoontje ontbindt niet, dus dan verandert er niets. -/
theorem art6_269_nietTerug (d e : Dag) : let brief (v : Verklaringsvorm) : Ontbindingswijze := .verklaring v ⟨some d, d, false, none⟩
    ((brief .schriftelijk).verbintenisGeldt e = true ↔ e ≤ d) ∧ (brief .schriftelijk).verbintenisGeldt (d + 1) = false ∧ (brief .mondeling).verbintenisGeldt e = true ∧ ((Ontbindingswijze.uitspraak d).verbintenisGeldt e = true ↔ e ≤ d) := by
  simp [Ontbindingswijze.verbintenisGeldt, Ontbindingswijze.op, Verklaringsvorm.voldoet, Bezorging.werktOp]

/-- Een prestatie tegen een prijs, met wat er al is gebeurd. -/
@[artikel "6:270", artikel "6:271"]
structure Ruil where
  prijs : Nat
  betaald : Nat
  /-- Het aantal gelijke delen dat de prestatie telt, zoals stoelen of maanden. Bij een vermindering in hoedanigheid: de waarde die zij zonder gebrek zou hebben; `geleverd` is dan de waarde die zij werkelijk heeft (`art6_270_hoedanigheid`). -/
  delen : Nat
  geleverd : Nat
  deriving DecidableEq, Repr

/-- Art. 6:270: na ontbinding van `weg` delen is de prijs naar evenredigheid lager, "in hoeveelheid of hoedanigheid". Bij gelijke delen, of bij delen van de waarde; naar boven afgerond op hele centen. -/
@[artikel "6:270"]
def Ruil.prijsNa (r : Ruil) (weg : Nat) : Nat := (r.prijs * (r.delen - weg) + (r.delen - 1)) / r.delen

/-- Art. 6:271: wat na ontbinding van `weg` delen terug moet: geld dat boven de nieuwe prijs is betaald, en geleverde delen boven wat blijft. Verplichtingen die nog niet waren nagekomen, vervallen. Leeskeuze: de niet geleverde delen vallen het eerst weg. -/
@[artikel "6:270", artikel "6:271"]
def Ruil.ongedaan (r : Ruil) (weg : Nat) : Nat × Nat := (r.betaald - r.prijsNa weg, r.geleverd - (r.delen - weg))

/-- Art. 6:271, eerste zin: wat partijen na ontbinding van `weg` delen nog moeten doen: het geld dat nog moet worden betaald en de delen die nog moeten worden geleverd. Van de rest zijn zij bevrijd. -/
@[artikel "6:270", artikel "6:271"]
def Ruil.nogTeVerrichten (r : Ruil) (weg : Nat) : Nat × Nat := (r.prijsNa weg - r.betaald, r.delen - weg - r.geleverd)

/-- **Bij volledige ontbinding gaat alles terug**: de prijs wordt nul, en wat is betaald en geleverd, moet ongedaan worden gemaakt. -/
theorem art6_271_allesTerug (r : Ruil) (h : 0 < r.delen) : r.prijsNa r.delen = 0 ∧ r.ongedaan r.delen = (r.betaald, r.geleverd) := by
  have : r.prijsNa r.delen = 0 := by simp only [Ruil.prijsNa, Nat.sub_self, Nat.mul_zero, Nat.zero_add]; exact Nat.div_eq_of_lt (by omega)
  simp [Ruil.ongedaan, this]

/-- **Na volledige ontbinding hoeft niemand nog iets te leveren of te betalen.** Bij gedeeltelijke ontbinding alleen wat er nog aan ontbreekt: van zes stoelen voor € 600 zijn er drie geleverd en is € 200 betaald; na ontbinding voor twee moeten er nog € 200 en één stoel komen. -/
theorem art6_271_bevrijd (r : Ruil) (h : 0 < r.delen) : r.nogTeVerrichten r.delen = (0, 0) ∧ let stoelen : Ruil := ⟨60000, 20000, 6, 3⟩
    stoelen.nogTeVerrichten 0 = (40000, 3) ∧ stoelen.nogTeVerrichten 2 = (20000, 1) ∧ stoelen.ongedaan 2 = (0, 0) :=
  ⟨by simp [Ruil.nogTeVerrichten, (art6_271_allesTerug r h).1], by decide⟩

/-- **Een machine van € 1.000 die door een gebrek 70% waard is, kost na gedeeltelijke ontbinding € 700** (art. 6:270, "hoedanigheid"). De koper houdt haar en krijgt € 300 terug. Kocht hij haar voor de halve waarde, dan daalt ook die prijs met 30%. -/
theorem art6_270_hoedanigheid : let machine (prijs : Nat) : Ruil := ⟨prijs, prijs, 100000, 70000⟩
    (machine 100000).prijsNa 30000 = 70000 ∧ (machine 100000).ongedaan 30000 = (30000, 0) ∧ (machine 50000).prijsNa 30000 = 35000 := by decide

/-- **Vier van de zes stoelen gekregen: ontbind voor twee en betaal twee derde.** De koper houdt de vier stoelen en krijgt van zijn € 600 er € 200 terug. Van € 1 voor drie delen blijft bij één deel 34 cent over: naar boven afgerond. -/
theorem art6_270_stoelen : let r : Ruil := ⟨60000, 60000, 6, 4⟩
    r.prijsNa 2 = 40000 ∧ r.ongedaan 2 = (20000, 0) ∧ r.ongedaan 6 = (60000, 4) ∧ (⟨100, 0, 3, 0⟩ : Ruil).prijsNa 2 = 34 := by decide

/-- **Van zes stoelen voor € 600 komen er twee niet**: ontbindt de koper voor wat ontbreekt, dan krijgt hij € 200 terug; rechtvaardigt het tekort ontbinding van het geheel, dan € 600 en gaan de vier stoelen terug. Vóór het verzuim verandert er niets (art. 6:265 met 6:270 en 6:271). -/
theorem art6_270_ontbindbareDelen : let t : Tekortkoming := { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.termijn 10] }
    let na (d : Dag) (geheel : Bool) := (⟨60000, 60000, 6, 4⟩ : Ruil).ongedaan (t.ontbindbareDelen d true [{ aantal := 2 }] 4 geheel)
    na 10 true = (0, 0) ∧ na 11 false = (20000, 0) ∧ na 11 true = (60000, 4) := by decide

/-- Art. 6:271 met art. 3:311 lid 2: de laatste dag om teruggave te vorderen, vijf jaar na de ontbinding, met stuiting en verlenging (art. 3:316–3:321). Teruggave is nakoming van een verbintenis, dus een schriftelijke aanmaning stuit al (art. 3:317 lid 1).
`none`: er is niet ontbonden, dus geen vordering, of er is wel ontbonden maar de termijn loopt niet af. `teruggaveMogelijk` maakt dat verschil. -/
@[artikel "6:271"]
def Ontbindingswijze.teruggaveUiterlijk (o : Ontbindingswijze) (handelingen : List (Dag × Stuitingshandeling) := []) (verlengingen : List Verlenging := []) : Option Dag :=
  o.op.bind fun d => (Vordering.ongedaanmaking d).laatsteDag.bind fun einde => verjaringMet einde (Vordering.ongedaanmaking d).duur (stuitingenVan true handelingen) verlengingen

/-- Art. 6:271 met art. 3:311 lid 2: is er op dag `d` een vordering tot ongedaanmaking die niet is verjaard? Zij ontstaat pas door de ontbinding. -/
@[artikel "6:271"]
def Ontbindingswijze.teruggaveMogelijk (o : Ontbindingswijze) (d : Dag) (handelingen : List (Dag × Stuitingshandeling) := []) (verlengingen : List Verlenging := []) : Bool :=
  o.op.any (· ≤ d) && !isVerjaard (o.teruggaveUiterlijk handelingen verlengingen) d

/-- **Wie alleen heeft gebeld, heeft nooit een vordering tot teruggave; echtgenoten houden haar zolang de verlenging loopt.** Anders kan het van de dag van de ontbinding tot en met vijf jaar later, of langer na een aanmaning. -/
theorem art6_271_teruggaveMogelijk (b : Bezorging) (e : Dag) : let o := Datum.nr ⟨2026, 12, 29⟩; let kan (d : Datum) (h : List (Dag × Stuitingshandeling) := []) (v : List Verlenging := []) := (Ontbindingswijze.uitspraak o).teruggaveMogelijk d.nr h v
    (Ontbindingswijze.verklaring .mondeling b).teruggaveMogelijk e = false ∧ kan ⟨2026, 12, 28⟩ = false ∧ kan ⟨2026, 12, 29⟩ = true ∧ kan ⟨2031, 12, 29⟩ = true ∧ kan ⟨2031, 12, 30⟩ = false ∧
    kan ⟨2031, 12, 30⟩ [(Datum.nr ⟨2030, 6, 1⟩, .aanmaning true none)] = true ∧ kan ⟨2031, 12, 30⟩ [] [{ grond := .echtgenotenOfPartners, van := o }] = true :=
  ⟨rfl, by decide +kernel⟩

/-- **Een ontbinding die niet werkt, geeft ook geen recht op teruggave.** Een geldige van 29 december 2026 geeft tot en met 29 december 2031, en na een aanmaning op 1 juni 2030 tot en met 1 juni 2035. Tussen echtgenoten loopt de termijn niet af. -/
theorem art6_271_termijn (b : Bezorging) : let d := Datum.nr ⟨2026, 12, 29⟩
    (Ontbindingswijze.verklaring .mondeling b).teruggaveUiterlijk = none ∧ (Ontbindingswijze.uitspraak d).teruggaveUiterlijk = some (Datum.nr ⟨2031, 12, 29⟩) ∧
    (Ontbindingswijze.uitspraak d).teruggaveUiterlijk [(Datum.nr ⟨2030, 6, 1⟩, .aanmaning true none)] = some (Datum.nr ⟨2035, 6, 1⟩) ∧ (Ontbindingswijze.uitspraak d).teruggaveUiterlijk [] [{ grond := .echtgenotenOfPartners, van := d }] = none :=
  ⟨rfl, by decide +kernel⟩

/-- Art. 6:272: sluit "de aard van de prestatie" uit dat zij ongedaan wordt gemaakt, zoals bij een geverfde muur, dan komt haar waarde bij ontvangst ervoor in de plaats. Voldeed zij niet, dan hoogstens wat zij voor de ontvanger echt waard was.
`none`: de aard sluit teruggave niet uit. Dan moet de prestatie zelf terug, ook als de ontvanger haar kwijt is; of hij dat moet vergoeden, volgt uit art. 6:273 en 6:74. -/
@[artikel "6:272" 1, artikel "6:272" 2]
def art6_272_waarde (aardSluitTeruggaveUit beantwoordde : Bool) (waarde werkelijkeWaarde : Nat) : Option Nat :=
  if aardSluitTeruggaveUit then some (if beantwoordde then waarde else min waarde werkelijkeWaarde) else none

/-- Art. 6:276: een onbekwame geeft alleen terug wat hem echt voordeel gaf of in de macht van zijn vertegenwoordiger kwam. -/
@[artikel "6:276"]
def art6_276_onbekwame (onbekwaam : Bool) (terug voordeelOfBijVertegenwoordiger : Nat) : Nat := if onbekwaam then min terug voordeelOfBijVertegenwoordiger else terug

/-- **Voor waardeloos werk hoeft niet te worden betaald**, en een kind dat het geld verspeelde, geeft niets terug. Een gestolen fiets valt niet onder art. 6:272: dat zij niet terug kan, ligt niet aan haar aard. -/
theorem art6_272_waardeloos (b : Bool) (w t : Nat) : art6_272_waarde true false w 0 = some 0 ∧ art6_272_waarde true true w 0 = some w ∧ art6_272_waarde true false 500 200 = some 200 ∧ art6_272_waarde true false 200 500 = some 200 ∧ art6_272_waarde false b w t = none ∧
    art6_276_onbekwame true t 0 = 0 ∧ art6_276_onbekwame false t 0 = t := by
  simp [art6_272_waarde, art6_276_onbekwame]

/-- Art. 6:273: de ontvanger moet vanaf het moment waarop deze redelijkerwijs rekening
moet houden met ontbinding ervoor zorgen dat de ongedaanmaking mogelijk blijft. -/
@[artikel "6:273"]
def art6_273_zorgplicht (ontvangen : Dag) (rekeningHoudenVanaf : Option Dag) (d : Dag) : Bool :=
  decide (ontvangen ≤ d) && rekeningHoudenVanaf.any (· ≤ d)

/-- Art. 6:273 en 6:84: komt het verlies van de prestatie op dag `d` voor rekening van de ontvanger? `onzorgvuldig`: dat hij niet zorgde als een zorgvuldig schuldenaar, is hem toe te rekenen; dat telt pas als de zorgplicht er al was (`art6_273_zorgplicht`).
Was hij toen met de teruggave in verzuim, dan ook zonder schuld, tenzij het aan de wederpartij is toe te rekenen (art. 6:84). `verzuimVanaf`: de eerste dag van dat verzuim, bij ontvangst te kwader trouw volgens `art6_274_verzuimVanaf`.
Leeskeuze: "geacht … in verzuim geweest te zijn" (art. 6:274) geldt ook voor art. 6:84. Andere lezing: het gaat alleen om de vertraging, zoals de rente. -/
@[artikel "6:273", artikel "6:84"]
def art6_273_toegerekend (ontvangen : Dag) (rekeningHoudenVanaf : Option Dag) (d : Dag) (onzorgvuldig : Bool) (verzuimVanaf : Option Dag := none) (aanWederpartij : Bool := false) : Bool :=
  (art6_273_zorgplicht ontvangen rekeningHoudenVanaf d && onzorgvuldig) || (verzuimVanaf.any (· ≤ d) && !aanWederpartij)

/-- Art. 6:273: wat de ontvanger betaalt als de prestatie op dag `d` bij hem verloren ging, met de toerekening van `art6_273_toegerekend`. `ookAndersGeleden`: de schade die de wederpartij ook bij tijdige teruggave had geleden. Die gaat er alleen af als hij enkel door zijn verzuim aansprakelijk is (art. 6:84).
Tweede zin: is het verlies hem niet toe te rekenen, dan geldt art. 6:78 en komt alleen een voordeel aan de wederpartij toe.
Leeskeuze: is het hem wel toe te rekenen, maar gaat de schade er volgens art. 6:84 geheel of voor een deel af, dan betaalt hij alleen de rest en houdt hij zijn voordeel, ook als dat groter is dan die rest en ook als hij te kwader trouw ontving. Art. 6:78 geldt naar de letter alleen als de tekortkoming "niet kan worden toegerekend".
Andere lezing: wie door zijn verzuim aansprakelijk is, mag niet beter af zijn dan wie dat niet is, en geeft dus ten minste het voordeel af. -/
@[artikel "6:273", artikel "6:84"]
def art6_273_vergoeding (ontvangen : Dag) (rekeningHoudenVanaf : Option Dag) (d : Dag) (onzorgvuldig : Bool) (schade voordeel : Nat)
    (redelijkMaximum : Option Nat := none) (verminderingen : List VerminderingVerrijking := []) (verzuimVanaf : Option Dag := none) (aanWederpartij : Bool := false) (ookAndersGeleden : Nat := 0) : Nat :=
  art6_78_vergoeding (art6_273_toegerekend ontvangen rekeningHoudenVanaf d onzorgvuldig verzuimVanaf aanWederpartij) schade voordeel
    (if art6_273_toegerekend ontvangen rekeningHoudenVanaf d onzorgvuldig then 0 else ookAndersGeleden) redelijkMaximum verminderingen

/-- De zorgplicht begint pas als zowel de prestatie is ontvangen als ontbinding
redelijkerwijs voorzienbaar is. Bij overmacht begrenst art. 6:212 de vergoeding. -/
theorem art6_273_zorgEnVoordeel :
    art6_273_zorgplicht 3 (some 6) 5 = false ∧ art6_273_zorgplicht 3 (some 6) 6 = true ∧
    art6_273_zorgplicht 7 (some 6) 6 = false ∧ art6_273_zorgplicht 7 (some 6) 7 = true ∧ art6_273_zorgplicht 3 none 6 = false ∧
    art6_273_vergoeding 3 (some 6) 6 false 5000 4000 (some 3000) = art6_212_vergoeding 5000 4000 (some 3000) ∧
    art6_273_vergoeding 3 (some 6) 6 false 5000 4000 (some 3000) = 3000 := by decide

/-- **Wie de fiets slordig kwijtraakt voordat hij een ontbinding kon zien aankomen, betaalt niets**; daarna de hele schade (art. 6:273). Kreeg hij er geld voor van een verzekeraar, dan komt dat wel aan de wederpartij toe. -/
theorem art6_273_voorDeZorgplicht : let betaalt (d : Dag) (slordig : Bool) (voordeel : Nat) := art6_273_vergoeding 3 (some 6) d slordig 5000 voordeel
    betaalt 5 true 0 = 0 ∧ betaalt 6 true 0 = 5000 ∧ betaalt 6 false 0 = 0 ∧ betaalt 5 true 4000 = 4000 := by decide

/-- Art. 6:273, tweede zin, met art. 6:78 lid 2: bestaat het voordeel uit een vordering op een derde, zoals een verzekeraar, dan kan de ontvanger voldoen door die over te dragen. -/
@[artikel "6:273"]
def art6_273_voldaanDoorOverdracht (ontvangen : Dag) (rekeningHoudenVanaf : Option Dag) (d : Dag) (onzorgvuldig : Bool) (schade voordeel : Nat) (overdracht : Overdracht)
    (redelijkMaximum : Option Nat := none) (verminderingen : List VerminderingVerrijking := []) (verzuimVanaf : Option Dag := none) (aanWederpartij : Bool := false) : Bool :=
  art6_78_voldaanDoorOverdracht (art6_273_toegerekend ontvangen rekeningHoudenVanaf d onzorgvuldig verzuimVanaf aanWederpartij) schade voordeel overdracht redelijkMaximum verminderingen

/-- **Is de fiets buiten zijn schuld gestolen, dan mag de ontvanger zijn vordering op de verzekeraar overdragen in plaats van te betalen.** Raakte hij haar kwijt door slordigheid terwijl hij al moest zorgen, dan niet. Zonder geldige overdracht of zonder iets verschuldigd te zijn evenmin. -/
theorem art6_273_verzekeraar : let cessie : Overdracht := { goed := .vordering .opNaam, levering := .akteEnMededeling }; let voldaan (d : Dag) (slordig : Bool) := art6_273_voldaanDoorOverdracht 3 (some 6) d slordig 5000 4000
    voldaan 6 false cessie = true ∧ voldaan 6 true cessie = false ∧ voldaan 5 true cessie = true ∧ voldaan 6 false { cessie with levering := .akte } = false ∧ art6_273_voldaanDoorOverdracht 3 (some 6) 6 false 5000 4000 cessie (some 0) = false := by decide

/-- Art. 6:274: de eerste dag waarop de ontvanger met de teruggave in verzuim is, bekeken op dag `d`. Nam hij de prestatie te kwader trouw aan terwijl ontbinding dreigde, dan wordt hij "na de ontbinding" geacht dat vanaf de ontvangst te zijn geweest; anders gelden de gewone regels (`gewoon`).
Is er nog niet ontbonden, dan hoeft er niets terug en is er dus geen verzuim (`none`). -/
@[artikel "6:274"]
def art6_274_verzuimVanaf (ontbondenOp : Option Dag) (d : Dag) (dreigdeOntbinding teKwaderTrouw : Bool) (ontvangen : Dag) (gewoon : Option Dag) : Option Dag :=
  if ontbondenOp.any (· ≤ d) then (if dreigdeOntbinding && teKwaderTrouw then some ontvangen else gewoon) else none

/-- **Wie nog snel een aanbetaling int terwijl hij weet dat het misgaat, is na de ontbinding in verzuim vanaf die dag**; wie te goeder trouw is, volgens de gewone regels. Kwam het nooit tot ontbinding, dan is niemand in verzuim. -/
theorem art6_274_aanbetaling (b o : Dag) (g : Option Dag) (x y : Bool) : art6_274_verzuimVanaf (some b) b true true o g = some o ∧ art6_274_verzuimVanaf (some b) b true false o g = g ∧ art6_274_verzuimVanaf (some b) b false true o g = g ∧
    art6_274_verzuimVanaf none b x y o g = none ∧ art6_274_verzuimVanaf (some (b + 1)) b x y o g = none := by simp [art6_274_verzuimVanaf, Nat.not_succ_le_self]

/-- **Dat kost hem rente vanaf de ontvangst** (art. 6:119). Een aanbetaling van € 1.000 op 1 maart 2025, ontbonden op 1 september en terugbetaald op 1 maart 2026: bij een verzonnen voet van 4% € 40. Wie te goeder trouw was en pas vanaf 1 september in verzuim is, betaalt € 19,83. -/
theorem art6_274_rente : let rente (kwaad : Bool) := (art6_274_verzuimVanaf (some (Datum.nr ⟨2025, 9, 1⟩)) (Datum.nr ⟨2026, 3, 1⟩) true kwaad (Datum.nr ⟨2025, 3, 1⟩) (some (Datum.nr ⟨2025, 9, 1⟩))).map (art6_119_rente (fun _ => 400) 100000 · (Datum.nr ⟨2026, 3, 1⟩))
    rente true = some 4000 ∧ rente false = some 1983 := by decide +kernel

/-- **Wie een zaak te kwader trouw aannam, draagt na de ontbinding ook het risico van brand** (art. 6:274 met 6:84). Ontvangen op dag 3, buiten zijn schuld verbrand op dag 6, ontbonden op dag 10: hij betaalt de schade, behalve wat de wederpartij ook anders had geleden of wat aan haar zelf ligt.
Te goeder trouw betaalt hij niets, behalve een voordeel zoals een verzekeringsuitkering. Dat voordeel houdt wie te kwader trouw was als de wederpartij alle schade ook anders had geleden (leeskeuze, zie `art6_273_vergoeding`). Was hij ook onzorgvuldig, dan gaat er niets af. Wie te kwader trouw was, kan ook zonder onzorgvuldigheid niet volstaan met de overdracht van zijn vordering op de verzekeraar, tenzij het verlies aan de wederpartij zelf ligt. -/
theorem art6_274_brand : let cessie : Overdracht := { goed := .vordering .opNaam, levering := .akteEnMededeling }; let verzuim (kwaad : Bool) := art6_274_verzuimVanaf (some 10) 10 true kwaad 3 none
    let betaalt (kwaad slordig aanWederpartij : Bool) (anders : Nat) := art6_273_vergoeding 3 (some 6) 6 slordig 5000 0 none [] (verzuim kwaad) aanWederpartij anders
    betaalt true false false 0 = 5000 ∧ betaalt false false false 0 = 0 ∧ betaalt true false false 2000 = 3000 ∧ betaalt true true false 2000 = 5000 ∧ betaalt true false true 0 = 0 ∧
    [true, false].map (fun kwaad => art6_273_vergoeding 3 (some 6) 6 false 5000 4000 none [] (verzuim kwaad) false 5000) = [0, 4000] ∧
    [2, 3].map (fun d => art6_273_toegerekend 3 none d false (some 3)) = [false, true] ∧
    [false, true].map (fun kwaad => art6_273_voldaanDoorOverdracht 3 (some 6) 6 false 5000 4000 cessie none [] (verzuim kwaad)) = [true, false] ∧
    art6_273_voldaanDoorOverdracht 3 (some 6) 6 false 5000 4000 cessie none [] (verzuim true) true = true := by decide

/-- Art. 6:275: bij ongedaanmaking worden de afgifte van vruchten en vergoeding
van kosten en schade afgerekend met art. 3:120–3:124. Voor een houder telt zijn verhouding
tot degene voor wie hij hield. De uitkomst is wat hij afgeeft en wat hij vergoed krijgt. -/
@[artikel "6:275"]
def art6_275_afrekening (rekening : Bezitsrekening) (teGoederTrouw : Bool)
    (houder : Option Houdersverhouding := none) (beperking : Option Vergoedingsbeperking := none) : Nat × Nat :=
  (rekening.afTeGeven teGoederTrouw,
    (rekening.vergoedingenVan teGoederTrouw houder beperking).totaal)

/-- Art. 6:275 met 3:121 lid 1 en 3: wat de ontvanger naast de prestatie zelf moet betalen of afgeven: de vruchten, en de schade die hij door een onrechtmatige daad aan de wederpartij toebracht. -/
@[artikel "6:275"]
def art6_275_verschuldigd (rekening : Bezitsrekening) (teGoederTrouw : Bool) (schades : List Bezittersschade) : Nat := art3_121_lid1_verschuldigd rekening teGoederTrouw schades

/-- **Een ontvanger te kwader trouw betaalt ook de schade die hij aanrichtte, niet alleen de vruchten** (art. 6:275 en 3:121 lid 1). Te goeder trouw alleen die van na het inroepen (lid 3). Zonder schade blijven de vruchten van `art6_275_afrekening` over.
Wie weet dat de levering niet rond is, maar meent en mocht menen dat hij het bezit rechtmatig kreeg, rekent af als iemand te goeder trouw (art. 3:120 lid 4). -/
theorem art6_275_schadeEnGoedeTrouw (r : Bezitsrekening) (g : Bool) : art6_275_verschuldigd r g [] = (art6_275_afrekening r g).1 ∧ art6_275_afrekening r (art3_120_lid4_alsTeGoederTrouw false true true) = art6_275_afrekening r true ∧
    art6_275_afrekening r (art3_120_lid4_alsTeGoederTrouw false true false) = art6_275_afrekening r false ∧
    let daad : OnrechtmatigeDaad := { gedraging := { inbreukOpRecht := true }, dader := { geboren := ⟨1990, 1, 1⟩, schuld := true }, op := ⟨2024, 3, 1⟩ }; let rekening : Bezitsrekening := { vruchtenVoorInroepen := 60, vruchtenNaInroepen := 40 }
    let schades : List Bezittersschade := [{ daad := daad, schade := 400 }, { daad := daad, schade := 30, naInroepen := true }]
    art6_275_verschuldigd rekening false schades = 530 ∧ art6_275_verschuldigd rekening true schades = 70 :=
  ⟨by simp [art6_275_verschuldigd, art3_121_lid1_verschuldigd, art6_275_afrekening], rfl, rfl, by decide⟩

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

/-- Art. 6:277 lid 2 met 6:78 lid 2: is de tekortkoming niet toe te rekenen en bestaat het voordeel uit een vordering op een derde, dan kan de schuldenaar voldoen door die over te dragen. -/
@[artikel "6:277" 2]
def art6_277_lid2_voldaanDoorOverdracht (toegerekend : Bool) (waardeBijNakoming waardeNaOntbinding voordeel : Nat) (overdracht : Overdracht)
    (redelijkMaximum : Option Nat := none) (verminderingen : List VerminderingVerrijking := []) : Bool :=
  art6_78_voldaanDoorOverdracht toegerekend (waardeBijNakoming - waardeNaOntbinding) voordeel overdracht redelijkMaximum verminderingen

/-- **Brandde de verkochte schuur buiten schuld af, dan kan de verkoper na de ontbinding zijn vordering op de verzekeraar overdragen** in plaats van de schade te vergoeden. Bij schuld niet, en ook niet als de koper door de ontbinding geen schade heeft. -/
theorem art6_277_lid2_verzekeraar : let cessie : Overdracht := { goed := .vordering .opNaam, levering := .akteEnMededeling }
    art6_277_lid2_voldaanDoorOverdracht false 1200 1000 500 cessie = true ∧ art6_277_vergoeding false 1200 1000 500 = 200 ∧ art6_277_lid2_voldaanDoorOverdracht true 1200 1000 500 cessie = false ∧
    art6_277_lid2_voldaanDoorOverdracht false 1000 1000 500 cessie = false ∧ art6_277_lid2_voldaanDoorOverdracht false 1200 1000 500 { cessie with levering := .akte } = false ∧
    art6_277_lid2_voldaanDoorOverdracht false 1200 1000 500 cessie (some 0) = false := by decide

/-- Art. 6:278: op welke grond de bevoordeelde partij de ongedaanmaking op gang bracht.
Bij ontbinding gaat het om een overeenkomst die al is uitgevoerd. -/
@[artikel "6:278" 1, artikel "6:278" 2]
inductive GrondOngedaanmaking where
  | ontbinding (alUitgevoerd : Bool)
  | andereGrond

/-- Art. 6:278 lid 1 en 2: de bijbetaling die de oorspronkelijke verhouding herstelt.
De bedragen zijn de oorspronkelijke en actuele waarden van wat de partij zou ontvangen
en teruggeven, in die volgorde. `koosDoorWijziging`: aannemelijk is dat de partij "zonder deze
wijziging" niet voor ongedaanmaking zou hebben gekozen. De wijziging hoeft niet de enige reden te
zijn: wie om een gebrek én de prijsdaling ontbindt, en het om het gebrek alleen niet had gedaan, betaalt bij. Bij positieve referentiewaarden ronden we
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
én bij ongedaanmaking op andere grond. Bij gelijke waardeverhouding is niets verschuldigd.
Een deel van een cent telt als hele cent: van 1 tegenover 3 wordt bij 4 1⅓ cent, dus 2. -/
theorem art6_278_hersteltVerhouding :
    art6_278_bijbetaling (.ontbinding true) true 100 200 150 200 = 100 ∧
    art6_278_bijbetaling (.ontbinding false) true 100 200 150 200 = 0 ∧
    art6_278_bijbetaling (.ontbinding true) false 100 200 150 200 = 0 ∧
    art6_278_bijbetaling .andereGrond true 100 200 150 200 = 100 ∧
    art6_278_bijbetaling .andereGrond true 100 200 150 300 = 0 ∧
    art6_278_bijbetaling (.ontbinding true) true 3 1 4 1 = 1 ∧ art6_278_bijbetaling (.ontbinding true) true 1 3 2 3 = 3 := by decide

/-- Art. 6:279 lid 1: gelden de bepalingen over wederkerige overeenkomsten ook voor deze overeenkomst? Er moeten tussen meer dan twee partijen verbintenissen uit voortvloeien, en haar aard mag zich niet verzetten. -/
@[artikel "6:279" 1]
def art6_279_lid1_overeenkomstig (partijen : Nat) (aardVerzetZich : Bool) : Bool := decide (2 < partijen) && !aardVerzetZich

/-- Art. 6:279 lid 1 met 6:262–6:264: kan een partij bij zo'n overeenkomst opschorten op een van de gronden voor wederkerige overeenkomsten? De grond gaat over de prestatie die daar voor haar tegenover staat. Art. 6:52 geldt los hiervan (`Opschortingsgrond.algemeen`). -/
@[artikel "6:279" 1]
def Opschortingsgrond.magMeerpartijenOpschorten (g : Opschortingsgrond) (b : Opschortingsbeletsel) (partijen : Nat) (aardVerzetZich : Bool) : Bool :=
  art6_279_lid1_overeenkomstig partijen aardVerzetZich && g.wederkerig && g.magOpschorten b

/-- **Ook bij drie partijen mag wie zijn tegenprestatie niet krijgt, zelf wachten**, zelfs als er zekerheid is gesteld (art. 6:264), tenzij de aard van de overeenkomst zich verzet, of hij de nakoming zelf verhindert. -/
theorem art6_279_lid1_opschorten : let g := Opschortingsgrond.nietNagekomen true false false
    g.magMeerpartijenOpschorten { zekerheidGesteld := true } 3 false = true ∧ g.magMeerpartijenOpschorten {} 3 true = false ∧ g.magMeerpartijenOpschorten {} 2 false = false ∧
    g.magMeerpartijenOpschorten { schuldeisersverzuim := true } 3 false = false ∧ (Opschortingsgrond.algemeen true true).magMeerpartijenOpschorten {} 3 false = false := by decide

/-- Art. 6:279 lid 2 en 3: de grond om een meerpartijenovereenkomst te ontbinden. Leeskeuze: dit zijn de enige twee. Lid 3 zegt "in ieder geval" en laat dus open of in andere gevallen, zoals wanneer niet alle overige partijen meedoen, ook kan worden ontbonden; daarvoor geeft de wet geen
maatstaf, en `Tekortkoming.magMeerpartijenOntbinden` geeft dan `false`. Andere lezing: dan beslissen lid 1 en art. 6:265. -/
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
    (tijdelijk : Option TijdelijkeOnmogelijkheid := none) : Bool :=
  art6_279_lid1_overeenkomstig partijen aardVerzetZich && t.magOntbinden d gerechtvaardigd tijdelijk &&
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
    t.magMeerpartijenOntbinden d 3 false true (.gezamenlijk true false) = false ∧
    t.magMeerpartijenOntbinden d 3 true true (.gezamenlijk true true) = false ∧
    t.magMeerpartijenOntbinden d 2 false true (.gezamenlijk true true) = false := by
  simp [Tekortkoming.magMeerpartijenOntbinden, art6_279_lid1_overeenkomstig, h]

/-- **Ook bij drie partijen kan wie zelf in verzuim was toen levering tijdelijk onmogelijk werd, alleen ontbinden als de schuldenaar slecht voor de prestatie zorgde** (art. 6:279 lid 1 met 6:266 lid 2), ook als zijn eigen verzuim al voorbij is. Stond het tekort al vóór de leverdag vast (art. 6:80), dan kan dat ook vóór die dag. -/
theorem art6_279_tijdelijk : let t : Tekortkoming := { opeisbaar := 10, schuldeiser := some { grond := .verhindering true true, van := 11, totEnMet := some 30 } }
    [false, true].map (fun zorg => t.magMeerpartijenOntbinden 31 3 false true (.individueel true) (some { sinds := 20, zorgTekort := zorg })) = [false, true] ∧
    ({ opeisbaar := 40, vervroeging := some (.vaststaand 10), schuldeiser := some { grond := .verhindering true true, van := 11, totEnMet := some 15 } } : Tekortkoming).magMeerpartijenOntbinden 20 3 false true (.individueel true) (some { sinds := 14, zorgTekort := true }) = true := by decide

end Wetgeving.BurgerlijkWetboek
