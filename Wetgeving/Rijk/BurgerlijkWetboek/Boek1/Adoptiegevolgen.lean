import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Omgang

/-!
# Burgerlijk Wetboek Boek 1: gezag en omgang na adoptie (art. 1:229 lid 4 en 5)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

Deze twee leden rekenen met de regels over gezag (titel 14) en omgang (titel 15). De rest van titel 12 staat in `Adoptie.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 1:229 lid 4: adoptiefouders "die niet met elkaar zijn gehuwd of door een geregistreerd partnerschap zijn verbonden oefenen door adoptie het gezag over de geadopteerde gezamenlijk uit". Het lid gaat over twee adoptiefouders: wie samen
adopteerden, of een adoptiefouder wiens levensgezel het kind later ook adopteert (`ouderIsAdoptiefouder`). Andere lezing: alleen wie samen adopteren. -/
@[artikel "1:229" 4]
def art1_229_lid4_gezamenlijk (v : Adoptievorm) (gehuwdOfPartners : Bool) (ouderIsAdoptiefouder : Bool := false) : Bool :=
  (v == .samen || (v == .partnerVanOuder && ouderIsAdoptiefouder)) && !gehuwdOfPartners

/-- Oefenen twee adoptiefouders het gezag samen uit? Zijn zij gehuwd of partners, dan volgt dat uit art. 1:251 (`Ouderrelatie.dragers`), anders uit art. 1:229 lid 4. -/
@[artikel "1:229" 4]
def adoptiefoudersGezamenlijkGezag (v : Adoptievorm) (gehuwdOfPartners : Bool) : Bool :=
  art1_229_lid4_gezamenlijk v gehuwdOfPartners || (v == .samen && ({ relatie := if gehuwdOfPartners then .gehuwdOfPartners else .ongehuwd none false } : Gezin).gezag.length == 2)

/-- **Wie samen adopteren, hebben altijd samen gezag, getrouwd of niet**; ongehuwde ouders door geboorte en vaststelling hebben dat niet vanzelf. Adopteert een levensgezel het kind van een adoptiefouder, dan ook; is die ouder dat door geboorte, dan zegt lid 4 niets. -/
theorem art1_229_lid4_altijd (g : Bool) : adoptiefoudersGezamenlijkGezag .samen g = true ∧ art1_229_lid4_gezamenlijk .alleen g true = false ∧
    ({ relatie := .ongehuwd none false } : Gezin).gezag = [.moeder] ∧ art1_229_lid4_gezamenlijk .partnerVanOuder false true = true ∧ art1_229_lid4_gezamenlijk .partnerVanOuder g false = false := by cases g <;> decide

/-- De omgang die de rechtbank na een adoptie laat bestaan met een ouder wiens band met het kind ophoudt. -/
@[artikel "1:229" 5]
structure Adoptieomgang where
  /-- Het kind had "op het tijdstip van de adoptie" omgang met die ouder. -/
  omgangBijAdoptie : Bool
  bandVervalt : Bool
  /-- De rechtbank bepaalt dat zij gerechtigd blijven tot omgang. -/
  rechterBepaalt : Bool
  /-- De gronden voor ontzegging van art. 1:377a lid 3, "van overeenkomstige toepassing", zoals zij zijn als de rechtbank beslist. -/
  ontzegging : Ontzeggingsfeiten
  /-- Art. 1:377a lid 2: "al dan niet voor bepaalde tijd"; de laatste dag van de regeling. -/
  tot : Option Dag := none
  /-- De dag vanaf wanneer een latere beslissing de omgang alsnog ontzegt (`Adoptieomgangsverzoeker.kanWijzigen`). -/
  ontzegdVanaf : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 1:229 lid 5 met art. 1:377a lid 2 en 3: hebben het kind en de vroegere ouder op deze dag recht op omgang met elkaar? "De rechter ontzegt": komt er na de beslissing een grond voor ontzegging bij, dan vervalt het recht pas als de
rechter het ontzegt. -/
@[artikel "1:229" 5]
def Adoptieomgang.rechtOp (o : Adoptieomgang) (op : Dag) : Bool :=
  art1_229_omgangBlijft o.omgangBijAdoptie o.bandVervalt o.rechterBepaalt && !o.ontzegging.ontzeggen && o.tot.all (fun d => decide (op ≤ d)) && o.ontzegdVanaf.all fun d => decide (op < d)

/-- Wie na de adoptie om een andere beslissing over de omgang vraagt of haar uitlokt. -/
@[artikel "1:229" 5]
inductive Adoptieomgangsverzoeker where
  /-- De ouder wiens band is opgehouden. -/
  | vroegereOuder
  | adoptiefouder
  /-- Art. 1:377g: het kind laat blijken dat het er prijs op stelt, en de rechter beslist ambtshalve. -/
  | kind (leeftijd : Nat) (redelijkeWaardering : Bool)
  deriving DecidableEq, Repr

/-- Welke eerdere beslissing over de omgang iemand gewijzigd wil zien. -/
@[artikel "1:229" 5]
inductive Omgangsbeslissing where
  /-- De omgang loopt, met of zonder regeling. -/
  | omgang
  | ontzegd (o : Ontzegging)
  deriving DecidableEq, Repr

/-- Art. 1:229 lid 5, tweede zin, met art. 1:377e en 1:377g: kan de rechter die beslissing na de adoptie wijzigen? De vroegere ouder krijgt "overeenkomstig" de plaats van de ouder in art. 1:377e. `grond`: gewijzigde omstandigheden of
onjuiste gegevens (lid 1). Zonder grond, na een jaar, kan alleen "een beslissing waarbij de omgang is ontzegd" worden gewijzigd (lid 2). -/
@[artikel "1:229" 5]
def Adoptieomgangsverzoeker.kanWijzigen (v : Adoptieomgangsverzoeker) (b : Omgangsbeslissing) (op : Dag) (grond : Bool) : Bool :=
  (match v with
    | .vroegereOuder | .adoptiefouder => true
    | .kind leeftijd waardering => art1_377g_ambtshalve true leeftijd waardering) &&
  match b with
    | .omgang => grond
    | .ontzegd o => o.wijzigbaar .ouder op grond

/-- **Na de adoptie kan een vroegere ouder alleen omgang houden die er al was, en een kind van twaalf met ernstige bezwaren houdt haar tegen.** -/
theorem art1_229_lid5_grenzen (o : Adoptieomgang) (op : Dag) :
    let k (n : Nat) (b : Bool) : Adoptieomgang := { omgangBijAdoptie := true, bandVervalt := true, rechterBepaalt := true, ontzegging := { leeftijdKind := n, ernstigeBezwarenKind := b } }
    { o with omgangBijAdoptie := false }.rechtOp op = false ∧ (k 12 true).rechtOp op = false ∧ (k 11 true).rechtOp op = true ∧ { k 11 false with bandVervalt := false }.rechtOp op = false ∧
      { k 11 false with tot := some op }.rechtOp (op + 1) = false := by
  refine ⟨rfl, rfl, rfl, rfl, by simp [Adoptieomgang.rechtOp]⟩

/-- **Krijgt het kind op zijn twaalfde ernstige bezwaren tegen de omgang die de rechter toestond, dan blijft het recht bestaan tot de rechter het ontzegt.** De adoptiefouder kan dat vragen, omdat de omstandigheden zijn gewijzigd; zonder zo'n grond kan omgang nooit
worden gewijzigd, hoelang zij ook loopt. -/
theorem art1_229_lid5_ontzeggen (v : Adoptieomgangsverzoeker) (op : Dag) :
    let o : Adoptieomgang := { omgangBijAdoptie := true, bandVervalt := true, rechterBepaalt := true, ontzegging := { leeftijdKind := 8 } }
    o.rechtOp op = true ∧ { o with ontzegdVanaf := some op }.rechtOp op = false ∧ { o with ontzegdVanaf := some (op + 1) }.rechtOp op = true ∧
      Adoptieomgangsverzoeker.adoptiefouder.kanWijzigen .omgang op true = true ∧ v.kanWijzigen .omgang op false = false := by
  refine ⟨rfl, by simp [Adoptieomgang.rechtOp], ?_, rfl, by simp [Adoptieomgangsverzoeker.kanWijzigen]⟩
  simp [Adoptieomgang.rechtOp, art1_229_omgangBlijft, Ontzeggingsfeiten.ontzeggen]

/-- **De vroegere ouder kan een jaar na een ontzegging opnieuw vragen, zonder nieuwe feiten.** Een kind onder de twaalf dat zijn belangen nog niet kan waarderen, kan de rechter er niet zelf toe brengen. -/
theorem art1_229_lid5_wijzigen :
    let o : Omgangsbeslissing := .ontzegd { gewijsde := Datum.nr ⟨2023, 2, 9⟩ }
    Adoptieomgangsverzoeker.vroegereOuder.kanWijzigen o (Datum.nr ⟨2024, 2, 8⟩) false = false ∧ Adoptieomgangsverzoeker.vroegereOuder.kanWijzigen o (Datum.nr ⟨2024, 2, 9⟩) false = true ∧
      Adoptieomgangsverzoeker.vroegereOuder.kanWijzigen o (Datum.nr ⟨2023, 6, 1⟩) true = true ∧
      (Adoptieomgangsverzoeker.kind 12 false).kanWijzigen o (Datum.nr ⟨2024, 2, 9⟩) false = true ∧ (Adoptieomgangsverzoeker.kind 11 false).kanWijzigen o (Datum.nr ⟨2024, 2, 9⟩) false = false := by decide +kernel

end Wetgeving.BurgerlijkWetboek
