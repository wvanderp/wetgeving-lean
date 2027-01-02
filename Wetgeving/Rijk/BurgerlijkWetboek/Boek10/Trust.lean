import Wetgeving.Rijk.BurgerlijkWetboek.Boek10.Goederenrecht

/-!
# Burgerlijk Wetboek Boek 10, titel 11: trustrecht (art. 10:142 t/m 10:144)

Bron: BWBR0030068, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0030068/2026-07-01>

Het Haags Trustverdrag 1985 heeft geen map; of iets een trust in de zin van art. 2 van dat verdrag is, en welke gevolgen art. 11 geeft, is
invoer.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 10:142 onder b: een trust als omschreven in art. 2 van het Haags Trustverdrag 1985, die door een wilsuiting in het leven is geroepen en
waarvan blijkt uit een geschrift. -/
structure Trust where
  /-- Invoer: aan de omschrijving van art. 2 van het verdrag is voldaan. -/
  volgensArtikel2 : Bool
  doorWilsuiting : Bool
  blijktUitGeschrift : Bool
  /-- De trustgoederen vormen een afgescheiden vermogen. -/
  afgescheidenVermogen : Bool := true
  deriving DecidableEq, Repr

/-- Art. 10:142: is dit een trust in de zin van de titel? -/
@[artikel "10:142"]
def Trust.isTrust (t : Trust) : Bool := t.volgensArtikel2 && t.doorWilsuiting && t.blijktUitGeschrift

/-- **Een trust uit de wet of zonder geschrift valt erbuiten.** -/
theorem art10_142_grenzen : Trust.isTrust ⟨true, true, true, true⟩ = true ∧ Trust.isTrust ⟨false, true, true, true⟩ = false ∧
    Trust.isTrust ⟨true, false, true, true⟩ = false ∧ Trust.isTrust ⟨true, true, false, true⟩ = false := by decide

/-- Art. 10:143: voor een registergoed in het afgescheiden trustvermogen kan de trustee verlangen dat de inschrijving op zijn naam en als trustee
staat, of zo dat de trust blijkt. -/
@[artikel "10:143"]
def art10_143_kanVerlangen (t : Trust) (inRegisterIngeschreven behoortTotTrustgoederen : Bool) : Bool :=
  t.isTrust && t.afgescheidenVermogen && inRegisterIngeschreven && behoortTotTrustgoederen

/-- **Zonder afgescheiden vermogen of register geen aanspraak.** -/
theorem art10_143_voorwaarden (t : Trust) : (t.afgescheidenVermogen = false → art10_143_kanVerlangen t true true = false) ∧
    art10_143_kanVerlangen t false true = false ∧ art10_143_kanVerlangen ⟨true, true, true, true⟩ true true = true := by
  refine ⟨fun h => ?_, ?_, by decide⟩ <;> simp [art10_143_kanVerlangen, *]

/-- Art. 10:144: Nederlandse bepalingen over eigendomsoverdracht, zekerheid of schuldeiserbescherming bij insolventie laten de gevolgen van art. 11
van het verdrag onverlet. `verdragsgevolg`: wat dat artikel meebrengt; `nlRegel`: wat de Nederlandse bepaling zou meebrengen. -/
@[artikel "10:144"]
def art10_144_gevolg {α : Type} (t : Trust) (verdragsgevolg : Option α) (nlRegel : α) : α :=
  if t.isTrust then art10_1_voorrang verdragsgevolg nlRegel else nlRegel

/-- **De erkende trust wint van art. 3:84 lid 3 en de insolventieregels,** maar alleen voor een trust in de zin van art. 10:142. -/
theorem art10_144_voorrang (t : Trust) (h : t.isTrust = true) : art10_144_gevolg t (some "afgescheiden") "boedel" = "afgescheiden" ∧
    art10_144_gevolg { t with blijktUitGeschrift := false } (some "afgescheiden") "boedel" = "boedel" := by
  refine ⟨by simp [art10_144_gevolg, h, art10_1_voorrang], by simp [art10_144_gevolg, Trust.isTrust]⟩

end Wetgeving.BurgerlijkWetboek
