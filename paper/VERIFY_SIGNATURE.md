# Cryptographic Signature Verification

- **Artifact manifest:** `SHA256SUMS`
- **SSH signature:** `SHA256SUMS.sig`
- **Public signing key:** `benfrohman_release_signing_ed25519.pub`
- **Key public line:** `ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAIFEjJNG85GYOSyKjo+p6hpxDig61adrXt5FwZ/hFa5VY Benjamin Frohman release signing 2027-01-01`

## Verify locally

```bash
printf "benfrohman@users.noreply.github.com %s
" "$(cat benfrohman_release_signing_ed25519.pub)" > allowed_signers
ssh-keygen -Y verify -f allowed_signers -I benfrohman@users.noreply.github.com -n file -s SHA256SUMS.sig < SHA256SUMS
sha256sum -c SHA256SUMS
```
