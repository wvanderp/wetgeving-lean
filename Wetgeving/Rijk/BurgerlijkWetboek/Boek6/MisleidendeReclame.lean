import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OneerlijkeHandelspraktijken
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OnrechtmatigeDaadGevolgen

/-!
# Burgerlijk Wetboek Boek 6: misleidende en vergelijkende reclame tussen bedrijven (art. 6:194–6:196)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

Art. 6:194 beschermt ondernemers; consumenten hebben de afdeling over oneerlijke handelspraktijken. Vergelijkende reclame (art. 6:194a) kan door beide regelingen onrechtmatig zijn.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Een mededeling over goederen of diensten (art. 6:194). -/
@[artikel "6:194" 1, artikel "6:194" 2, artikel "6:194" 3]
structure Reclamemededeling where
  /-- De goederen of diensten worden in beroep of bedrijf aangeboden, door hem of door wie hem inhuurt. -/
  zakelijkAangeboden : Bool := true
  /-- Zij is openbaar gemaakt, of (bij een omissie) specifiek op een ander gericht. -/
  openbaar : Bool := true
  gericht : Bool := false
  /-- Lid 1: zij is in een of meer opzichten misleidend, zoals over aard, herkomst, voorraad, prijs, onderscheidingen, voorwaarden, garantie of identiteit. -/
  misleidend : Bool := false
  /-- Lid 2 en 3: wat er met essentiële informatie gebeurde. `none`: er is geen omissie aangevoerd. -/
  omissie : Option (Informatielot × Bool) := none
  /-- Lid 2 en 3: de ander nam daardoor een besluit dat hij anders niet had genomen, of kon dat doen. -/
  anderBesluit : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:194 lid 2–4: een misleidende omissie, beoordeeld zoals bij consumenten (art. 6:193d lid 4). -/
@[artikel "6:194" 2, artikel "6:194" 3, artikel "6:194" 4]
def Reclamemededeling.misleidendeOmissie (r : Reclamemededeling) : Bool := (r.openbaar || r.gericht) && r.omissie.any fun (l, e) => l.misleidendeOmissie e r.anderBesluit

/-- Art. 6:194 lid 1 en 2: is de mededeling onrechtmatig jegens deze ander? Alleen jegens wie handelt in de uitoefening van zijn bedrijf. -/
@[artikel "6:194" 1, artikel "6:194" 2]
def Reclamemededeling.onrechtmatig (r : Reclamemededeling) (inBedrijf : Bool) : Bool := r.zakelijkAangeboden && inBedrijf && ((r.openbaar && r.misleidend) || r.misleidendeOmissie)

/-- Art. 6:194 lid 4: van de lijst bij een uitnodiging tot aankoop gelden alleen onder a tot en met d van art. 6:193e overeenkomstig. -/
@[artikel "6:194" 4]
def art6_194_lid4_overeenkomstig : Aankoopinformatie → Bool
  | .kenmerken | .identiteitEnAdres | .prijs | .afwijkendeUitvoering _ => true
  | .herroepingsrecht _ | .aanbiederIsHandelaar _ => false

/-- **Een misleidende folder is jegens een ondernemer onrechtmatig volgens art. 6:194 en jegens een consument volgens art. 6:193b**, nooit volgens allebei tegelijk. Een ondernemer krijgt minder te horen: over een herroepingsrecht hoeft niets te staan. -/
theorem art6_194_naastConsument (p : Partij) (r : Reclamemededeling) (b : Bool) (h : p.consument = true) : r.onrechtmatig p.inBeroepOfBedrijf = false ∧ art6_194_lid4_overeenkomstig (.herroepingsrecht b) = false ∧ (Aankoopinformatie.herroepingsrecht true).essentieel true false = true := by
  simp only [Partij.consument, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨by simp [Reclamemededeling.onrechtmatig, h.2], rfl, rfl⟩

/-- **Gerichte misleiding, zoals een spookfactuur, valt alleen onder de regel als er iets essentieels ontbreekt of verborgen is**: lid 1 vraagt openbaarmaking. -/
theorem art6_194_spookfactuur : ({ openbaar := false, gericht := true, misleidend := true } : Reclamemededeling).onrechtmatig true = false ∧
    ({ openbaar := false, gericht := true, omissie := some (.verborgen, true), anderBesluit := true } : Reclamemededeling).onrechtmatig true = true := by decide

/-- Vergelijkende reclame: een concurrent of zijn aanbod wordt genoemd, uitdrukkelijk of impliciet (art. 6:194a). -/
@[artikel "6:194a" 1, artikel "6:194a" 2, artikel "6:194a" 3]
structure VergelijkendeReclame where
  /-- Lid 1. -/
  noemtConcurrent : Bool := true
  /-- a: misleidend, ook volgens art. 6:193c–6:193g. -/
  misleidend : Bool := false
  /-- b: vergelijkt wat in dezelfde behoefte voorziet of hetzelfde doel heeft. -/
  zelfdeBehoefte : Bool := true
  /-- c: objectief, over wezenlijke, relevante, controleerbare en representatieve kenmerken. -/
  objectief : Bool := true
  /-- d -/ schaptVerwarring : Bool := false
  /-- e: schaadt de goede naam of is kleinerend. -/
  kleinerend : Bool := false
  /-- f: bij een product met een benaming van oorsprong: vergeleken met een product met dezelfde benaming. `none`: niet van toepassing. -/
  zelfdeBenaming : Option Bool := none
  /-- g -/ oneerlijkVoordeel : Bool := false
  /-- h: stelt iets voor als imitatie of namaak van een beschermd merk. -/
  alsImitatie : Bool := false
  /-- Lid 3: verwijst naar een speciale aanbieding; en vermeldt duidelijk het einde (en zo nodig het begin), of "zolang de voorraad strekt". -/
  specialeAanbieding : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 6:194a lid 2 en 3: is de vergelijking geoorloofd? -/
@[artikel "6:194a" 1, artikel "6:194a" 2, artikel "6:194a" 3]
def VergelijkendeReclame.geoorloofd (v : VergelijkendeReclame) : Bool :=
  !v.noemtConcurrent || (!v.misleidend && v.zelfdeBehoefte && v.objectief && !v.schaptVerwarring && !v.kleinerend && v.zelfdeBenaming.getD true && !v.oneerlijkVoordeel && !v.alsImitatie && v.specialeAanbieding.getD true)

/-- **"Goedkoper dan supermarkt X" mag, als het klopt en controleerbaar is; "ruikt als merk Y" mag niet.** Champagne mag alleen met champagne worden vergeleken. -/
theorem art6_194a_voorbeelden : ({} : VergelijkendeReclame).geoorloofd = true ∧ ({ objectief := false } : VergelijkendeReclame).geoorloofd = false ∧ ({ alsImitatie := true } : VergelijkendeReclame).geoorloofd = false ∧
    ({ zelfdeBenaming := some false } : VergelijkendeReclame).geoorloofd = false ∧ ({ specialeAanbieding := some false } : VergelijkendeReclame).geoorloofd = false := by decide

/-- **Wat jegens een consument een misleidende praktijk is, is in vergelijkende reclame ook jegens de concurrent ongeoorloofd** (lid 2 onder a). -/
theorem art6_194a_metConsument (g : Oneerlijkheidsgrond) (v : VergelijkendeReclame) (hn : v.noemtConcurrent = true) (h : g.misleidend = true) : ({ v with misleidend := g.misleidend } : VergelijkendeReclame).geoorloofd = false := by
  simp [VergelijkendeReclame.geoorloofd, hn, h]

/-! ## Bewijs, schade en verbod (art. 6:195 en 6:196) -/

/-- Degene die wordt aangesproken (art. 6:195). -/
@[artikel "6:195" 1, artikel "6:195" 2]
structure Adverteerder where
  /-- Hij heeft inhoud en inkleding geheel of ten dele zelf bepaald of laten bepalen. Een drukker of zender doet dat niet. -/
  bepaaldeInhoud : Bool
  bewijstGeenSchuld : Bool := false
  bewijstNietVoorRekening : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:195 lid 1: moet hij de juistheid en volledigheid van de feiten bewijzen? Bij vergelijkende reclame binnen korte termijn. -/
@[artikel "6:195" 1]
def Adverteerder.bewijstFeiten (a : Adverteerder) : Bool := a.bepaaldeInhoud

/-- Art. 6:195 lid 2: is hij voor de schade aansprakelijk als onrechtmatig is gehandeld? Voor wie de inhoud niet bepaalde, geldt dit lid niet; dan blijft art. 6:162 met de gewone bewijslast. -/
@[artikel "6:195" 2]
def Adverteerder.aansprakelijk (a : Adverteerder) (onrechtmatig : Bool) : Bool := onrechtmatig && a.bepaaldeInhoud && !(a.bewijstGeenSchuld && a.bewijstNietVoorRekening)

/-- Art. 6:196 lid 1: kan de rechter de mededeling verbieden en een rectificatie bevelen? Schade of dreigende schade is genoeg. -/
@[artikel "6:196" 1]
def art6_196_verbodEnRectificatie (onrechtmatig schadeOfDreiging gevorderd : Bool) : Bool := onrechtmatig && schadeOfDreiging && gevorderd

/-- Art. 6:196 lid 2: wordt het bevel gegeven tegen iemand die niet voor de schade aansprakelijk is, dan kan de rechter de kosten (deels) bij de eiser leggen, zoals in art. 6:167 lid 3. -/
@[artikel "6:196" 2]
def Adverteerder.kostenVoorEiser (a : Adverteerder) (onrechtmatig : Bool) (kosten deel : Nat) : Nat :=
  Publicatie.kostenVoorEiser { feitelijk := true, onjuistOfMisleidend := onrechtmatig, aansprakelijk := a.aansprakelijk onrechtmatig, alleenOnbekendheid := !a.aansprakelijk onrechtmatig } kosten deel

/-- **De krant die de advertentie plaatste, moet haar niet meer plaatsen maar betaalt geen schade, en de kosten kunnen voor de eiser zijn.** De adverteerder zelf betaalt wel, en moet zijn cijfers bewijzen. -/
theorem art6_195_krant (k : Nat) : let krant : Adverteerder := { bepaaldeInhoud := false }
    let adverteerder : Adverteerder := { bepaaldeInhoud := true }
    art6_196_verbodEnRectificatie true true true = true ∧ krant.aansprakelijk true = false ∧ krant.kostenVoorEiser true k k = k ∧ krant.bewijstFeiten = false ∧ adverteerder.aansprakelijk true = true ∧ adverteerder.kostenVoorEiser true k k = 0 ∧ adverteerder.bewijstFeiten = true := by
  simp [art6_196_verbodEnRectificatie, Adverteerder.aansprakelijk, Adverteerder.kostenVoorEiser, Publicatie.kostenVoorEiser, Publicatie.rectificatie, Adverteerder.bewijstFeiten]

/-- **Voor een verbod is een dreiging genoeg, voor vergoeding niet.** -/
theorem art6_196_dreiging (a : Adverteerder) : art6_196_verbodEnRectificatie true true true = true ∧ art6_196_verbodEnRectificatie true false true = false ∧ a.aansprakelijk false = false := by simp [art6_196_verbodEnRectificatie, Adverteerder.aansprakelijk]

/-- **De adverteerder is pas vrij als hij twee dingen bewijst**: geen schuld, en ook geen andere grond waarop de reclame voor zijn rekening komt (art. 6:195 lid 2). -/
theorem art6_195_tweeBewijzen : (Adverteerder.mk true true false).aansprakelijk true = true ∧ (Adverteerder.mk true false true).aansprakelijk true = true ∧ (Adverteerder.mk true true true).aansprakelijk true = false := by decide

end Wetgeving.BurgerlijkWetboek
